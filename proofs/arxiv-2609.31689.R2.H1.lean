import OMAReductions.R_arxiv_2609_31689_R2

/- Certificate checks are intentionally synchronised in small groups through
   proof-valued definitions, so independent pending proofs do not
   exhaust memory. Each numerical proof is still checked by kernel reduction. -/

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

-- Sphere4Angles
section
open scoped BigOperators

namespace Sphere4Angles
open Sphere4Projection

variable {ι ν : Type*} [Fintype ι] [Fintype ν] [DecidableEq ν]

private theorem squared_dot_coord_pair {l : ℝ} (X : ι → ν → ℝ)
    (hNorm : ∀ j, ∑ a, (X j a)^2 = 1)
    (h4 : ∀ a b c e, ∑ j, X j a * X j b * X j c * X j e =
      l*(delta a b * delta c e + delta a c * delta b e + delta a e * delta b c))
    (i : ι) (a b : ν) :
    ∑ j, (dot (X i) (X j))^2*(X j a*X j b) =
      l*(delta a b+2*(X i a*X i b)) := by
  let f (j : ι) := X j a * X j b
  change ∑ j, (dot (X i) (X j))^2*f j = _
  simp only [pow_two, mul_comm (dot (X i) _ * dot (X i) _) (f _)]
  rw [weighted_dot_pair X f (X i) (X i)]
  have hs (u v : ν) : (∑ j, f j*(X j u*X j v)) =
      l*(delta u v*delta a b + delta u a*delta v b + delta u b*delta v a) := by
    have he (j : ι) : f j*(X j u*X j v) = X j u*X j v*X j a*X j b := by dsimp [f]; ring
    simp only [he,h4]
  simp_rw [hs,mul_add,Finset.sum_add_distrib]
  simp only [delta,mul_ite,mul_one,mul_zero]
  simp [eq_comm,Finset.sum_add_distrib,mul_add]
  have he (u : ν) : X i u * (X i u*l) = (X i u)^2*l := by ring
  simp only [he, ← Finset.sum_mul,hNorm,one_mul]
  ring

theorem cube_pair {l : ℝ} (X : ι → ν → ℝ)
    (hNorm : ∀ j, ∑ a, (X j a)^2 = 1)
    (h4 : ∀ a b c e, ∑ j, X j a * X j b * X j c * X j e =
      l*(delta a b * delta c e + delta a c * delta b e + delta a e * delta b c))
    (i k : ι) :
    ∑ j, (dot (X i) (X j))^3*dot (X k) (X j) = 3*l*dot (X i) (X k) := by
  let A (j : ι) := dot (X i) (X j)
  let B (j : ι) := dot (X k) (X j)
  have he (j : ι) : (A j)^3*B j=(A j)^2*(A j*B j) := by ring
  change ∑ j, (A j)^3*B j = _
  simp only [he]
  rw [weighted_dot_pair X (fun j => (A j)^2) (X i) (X k)]
  simp_rw [A,squared_dot_coord_pair X hNorm h4,mul_add,Finset.sum_add_distrib]
  simp only [delta,mul_ite,mul_one,mul_zero]
  simp [eq_comm,Finset.sum_add_distrib,mul_add]
  have e0 (a : ν) : X i a*(X k a*l) = l*(X i a*X k a) := by ring
  have e1 (a b : ν) : X k b*(l*(2*(X i a*X i b))) =
      (2*l*X i a)*(X k b*X i b) := by ring
  have ei : ∑ b, X k b*X i b = dot (X i) (X k) := by
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [e0,e1, ← Finset.mul_sum, ei]
  have e2 (a : ν) : X i a*(2*l*X i a * dot (X i) (X k)) =
      (X i a)^2*(2*l*dot (X i) (X k)) := by ring
  simp only [e2, ← Finset.sum_mul, hNorm, one_mul, dot]
  ring

noncomputable def moment (n d t : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => n
  | 0, 2 | 2, 0 => n/d
  | 1, 1 => (n/d)*t
  | 0, 4 | 4, 0 => 3*(n/(d*(d+2)))
  | 1, 3 | 3, 1 => 3*(n/(d*(d+2)))*t
  | 2, 2 => (n/(d*(d+2)))*(1+2*t^2)
  | _, _ => 0

theorem two_anchor_moment {n d : ℝ} (X : ι → ν → ℝ)
    (hc : (Fintype.card ι : ℝ) = n)
    (hNorm : ∀ j, ∑ a, (X j a)^2=1)
    (h1 : ∀ a, ∑ j, X j a=0)
    (h2 : ∀ a b, ∑ j, X j a*X j b=(n/d)*delta a b)
    (h3 : ∀ a b c, ∑ j, X j a*X j b*X j c=0)
    (h4 : ∀ a b c e, ∑ j, X j a*X j b*X j c*X j e =
      (n/(d*(d+2)))*(delta a b*delta c e+delta a c*delta b e+delta a e*delta b c))
    (i k : ι) {r s : ℕ} (h : r+s ≤ 4) :
    ∑ j, (dot (X i) (X j))^r * (dot (X k) (X j))^s =
      moment n d (dot (X i) (X k)) r s := by
  let G i j := dot (X i) (X j)
  change (∑ j, (G i j)^r*(G k j)^s) = moment n d (G i k) r s
  have M : PairedMoments n d G := paired_of_coordinate_moments X hNorm h1 h2 h3 h4
  have hm j : (∑ l, (G j l)^2) = n/d := by simpa [pow_two,M.diag] using M.second j j
  have ht j : (∑ l, (G j l)^3) = 0 := by simpa [pow_succ] using M.third j j
  have hq j : (∑ l, (G j l)^4) = 3*(n/(d*(d+2))) := by
    have he (y : ℝ) : y^2*y^2=y^4 := by ring
    have hh := M.fourth j j
    rw [M.diag] at hh
    simp only [he] at hh
    rw [hh]
    ring
  have hh i k : (∑ l, (G i l)^3*G k l) = 3*(n/(d*(d+2)))*G i k :=
    cube_pair X hNorm h4 i k
  have rc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  have sc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  rcases rc with rfl|rfl|rfl|rfl|rfl <;> rcases sc with rfl|rfl|rfl|rfl|rfl
  all_goals try (omega)
  all_goals simp only [moment,pow_zero,pow_one,mul_one,one_mul,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,hc,M.row,M.second,hm,ht,hq,M.third,M.fourth,hh]
  · simpa only [mul_comm (G i _)] using M.third k i
  · simpa only [mul_comm (G i _),M.symm k i] using hh k i

theorem erased_two_anchor_moment [DecidableEq ι] (G : ι → ι → ℝ) (n d : ℝ)
    (hdiag : ∀ i, G i i=1) (hsym : ∀ i k, G i k=G k i)
    (i k : ι) (hik : i ≠ k) (r s : ℕ)
    (h : (∑ j, (G i j)^r*(G k j)^s)=moment n d (G i k) r s) :
    (∑ j ∈ ((Finset.univ.erase i).erase k), (G i j)^r*(G k j)^s) =
      moment n d (G i k) r s - (G i k)^r - (G i k)^s := by
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  have hk : k ∈ (Finset.univ : Finset ι).erase i := Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_univ k⟩
  have e1 := Finset.sum_erase_add _ (fun j => (G i j)^r*(G k j)^s) hi
  have e2 := Finset.sum_erase_add _ (fun j => (G i j)^r*(G k j)^s) hk
  simp only [h,hdiag,hsym k i,one_pow,one_mul] at e1
  simp only [hdiag,one_pow,mul_one] at e2
  linarith only [e1,e2]

omit [DecidableEq ν] in
theorem shifted_trig_zero (θ f : ι → ℝ) (s : ℝ)
    (hc : ∑ j, Real.cos (θ j)*f j=0) (hs : ∑ j, Real.sin (θ j)*f j=0) :
    (∑ j, Real.cos (θ j-s)*f j)=0 ∧ (∑ j, Real.sin (θ j-s)*f j)=0 := by
  constructor
  · have he (j : ι) : Real.cos (θ j-s)*f j =
        Real.cos s*(Real.cos (θ j)*f j)+Real.sin s*(Real.sin (θ j)*f j) := by rw [Real.cos_sub]; ring
    simp only [he,Finset.sum_add_distrib, ← Finset.mul_sum,hc,hs,mul_zero,add_zero]
  · have he (j : ι) : Real.sin (θ j-s)*f j =
        Real.cos s*(Real.sin (θ j)*f j)-Real.sin s*(Real.cos (θ j)*f j) := by rw [Real.sin_sub]; ring
    simp only [he,Finset.sum_sub_distrib, ← Finset.mul_sum,hc,hs,mul_zero,sub_self]

theorem phased_two_anchor_erased [DecidableEq ι] {n d : ℝ} {X : ι → ν → ℝ} {θ : ι → ℝ}
    (P : PhaseData n d X θ) (hNorm : ∀ j, ∑ a, (X j a)^2=1)
    (i k : ι) (hik : i ≠ k) {p q : ℕ} (hl : p+q ≤ 2) :
    let G i j := dot (X i) (X j)
    let V := θ k-θ i
    (∑ j ∈ ((Finset.univ.erase i).erase k),
        Real.cos (θ j-θ i)*((G i j)^p*(G k j)^q)) =
      -(G i k)^q-Real.cos V*(G i k)^p ∧
    (∑ j ∈ ((Finset.univ.erase i).erase k),
        Real.sin (θ j-θ i)*((G i j)^p*(G k j)^q)) =
      -Real.sin V*(G i k)^p := by
  dsimp only
  let G i j := dot (X i) (X j)
  let f (j : ι) := (G i j)^p*(G k j)^q
  let V := θ k-θ i
  have hdiag (j : ι) : G j j=1 := by simpa only [G,dot,pow_two] using hNorm j
  have hsym (j l : ι) : G j l=G l j := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h := shifted_trig_zero θ f (θ i) (P.cosMixed (X i) (X k) hl) (P.sinMixed (X i) (X k) hl)
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  have hk : k ∈ (Finset.univ : Finset ι).erase i := Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_univ k⟩
  constructor
  · have e1 := Finset.sum_erase_add _ (fun j => Real.cos (θ j-θ i)*f j) hi
    have e2 := Finset.sum_erase_add _ (fun j => Real.cos (θ j-θ i)*f j) hk
    rw [h.1] at e1
    simp only [sub_self,Real.cos_zero,one_mul,f,hdiag,hsym k i,one_pow] at e1
    simp only [f,hdiag,one_pow,mul_one] at e2
    change (∑ j ∈ ((Finset.univ.erase i).erase k), Real.cos (θ j-θ i)*((G i j)^p*(G k j)^q)) =
      -(G i k)^q-Real.cos V*(G i k)^p
    dsimp [V]
    linarith only [e1,e2]
  · have e1 := Finset.sum_erase_add _ (fun j => Real.sin (θ j-θ i)*f j) hi
    have e2 := Finset.sum_erase_add _ (fun j => Real.sin (θ j-θ i)*f j) hk
    rw [h.2] at e1
    simp only [sub_self,Real.sin_zero,zero_mul,add_zero] at e1
    simp only [f,hdiag,one_pow,mul_one] at e2
    change (∑ j ∈ ((Finset.univ.erase i).erase k), Real.sin (θ j-θ i)*((G i j)^p*(G k j)^q)) =
      -Real.sin V*(G i k)^p
    dsimp [V]
    linarith only [e1,e2]

omit [DecidableEq ν] in
theorem phased_second_erased [DecidableEq ι] {n d : ℝ} {X : ι → ν → ℝ} {θ : ι → ℝ}
    (P : PhaseData n d X θ) (i k : ι) (hik : i ≠ k) :
    (∑ j ∈ ((Finset.univ.erase i).erase k), Real.cos (2*(θ j-θ i))) =
      -1-Real.cos (2*(θ k-θ i)) ∧
    (∑ j ∈ ((Finset.univ.erase i).erase k), Real.sin (2*(θ j-θ i))) =
      -Real.sin (2*(θ k-θ i)) := by
  have h := shifted_trig_zero (fun j => 2*θ j) (fun _ => 1) (2*θ i)
    (by simpa only [mul_one] using P.cosDouble) (by simpa only [mul_one] using P.sinDouble)
  simp only [mul_one,← mul_sub] at h
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  have hk : k ∈ (Finset.univ : Finset ι).erase i := Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_univ k⟩
  constructor
  · have e1 := Finset.sum_erase_add _ (fun j => Real.cos (2*(θ j-θ i))) hi
    have e2 := Finset.sum_erase_add _ (fun j => Real.cos (2*(θ j-θ i))) hk
    rw [h.1,sub_self,mul_zero,Real.cos_zero] at e1
    linarith only [e1,e2]
  · have e1 := Finset.sum_erase_add _ (fun j => Real.sin (2*(θ j-θ i))) hi
    have e2 := Finset.sum_erase_add _ (fun j => Real.sin (2*(θ j-θ i))) hk
    rw [h.2,sub_self,mul_zero,Real.sin_zero] at e1
    linarith only [e1,e2]

omit [DecidableEq ν] in
theorem point_from_phase [DecidableEq ι] {n d : ℝ} {X : ι → ν → ℝ} {θ : ι → ℝ}
    (I : Identities n d (fun i j => dot (X i) (X j))) (P : PhaseData n d X θ)
    (hd : d+2 ≠ 0) (i j : ι) (hij : i ≠ j) :
    let G i j := dot (X i) (X j)
    G i j = ((if H d G i j < 0 then -1 else 1) *
      Real.sqrt (d+3-(4*(d+2)/d)*Real.cos (θ i-θ j)) - 1) / (d+2) := by
  dsimp only
  let G i j := dot (X i) (X j)
  have hh := I.entrySq i j hij
  rw [P.gram i j] at hh
  change (H d G i j)^2 = _ at hh
  change G i j = ((if H d G i j < 0 then -1 else 1) * _ - 1)/(d+2)
  rw [← hh,Real.sqrt_sq_eq_abs,eq_div_iff hd]
  by_cases hs : H d G i j < 0
  · rw [if_pos hs,abs_of_neg hs]
    unfold H
    ring
  · rw [if_neg hs,abs_of_nonneg (le_of_not_gt hs)]
    unfold H
    ring

omit [DecidableEq ν] in
theorem gram3_nonnegative (a b c : ν → ℝ)
    (ha : dot a a=1) (hb : dot b b=1) (hc : dot c c=1) :
    0 ≤ 1+2*dot a b*dot a c*dot b c - (dot a b)^2-(dot a c)^2-(dot b c)^2 := by
  let x := dot a b
  let y := dot a c
  let z := dot b c
  let B (j : ν) := b j-x*a j
  let C (j : ν) := c j-y*a j
  have hB : (∑ j, (B j)^2)=1-x^2 := by
    have he (j : ν) : (B j)^2 = b j*b j-(2*x)*(a j*b j)+x^2*(a j*a j) := by dsimp [B]; ring
    simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum]
    change dot b b-(2*x)*dot a b+x^2*dot a a=1-x^2
    rw [ha,hb]
    change 1-(2*x)*x+x^2*1=1-x^2
    ring
  have hC : (∑ j, (C j)^2)=1-y^2 := by
    have he (j : ν) : (C j)^2 = c j*c j-(2*y)*(a j*c j)+y^2*(a j*a j) := by dsimp [C]; ring
    simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum]
    change dot c c-(2*y)*dot a c+y^2*dot a a=1-y^2
    rw [ha,hc]
    change 1-(2*y)*y+y^2*1=1-y^2
    ring
  have hBC : (∑ j, B j*C j) = z-x*y := by
    have he (j : ν) : B j*C j = b j*c j-y*(a j*b j)-x*(a j*c j)+(x*y)*(a j*a j) := by
      dsimp [B,C]; ring
    simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum]
    change z-y*x-x*y+(x*y)*dot a a=z-x*y
    rw [ha]
    ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ B C
  rw [hB,hC,hBC] at h
  change 0 ≤ 1+2*x*y*z-x^2-y^2-z^2
  nlinarith only [h]

omit [Fintype ι] [Fintype ν] [DecidableEq ν] in
theorem squeeze_integer_sum (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℝ) (a : ι → ℤ) (k : ℤ)
    (hf : ∑ j ∈ s, f j = 0) (hg : ∑ j ∈ s, g j = 0)
    (hp : ∀ j ∈ s, (k : ℝ)/(s.card : ℝ) < f j+(a j : ℝ))
    (hm : ∀ j ∈ s, -((k : ℝ)+1)/(s.card : ℝ) < g j-(a j : ℝ)) : False := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have pl := Finset.sum_lt_sum_of_nonempty hs hp
  have ml := Finset.sum_lt_sum_of_nonempty hs hm
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib, hf,hg,zero_add,zero_sub,Finset.sum_const,
     nsmul_eq_mul] at pl ml
  have e (x : ℝ) : (s.card : ℝ)*(x/(s.card : ℝ))=x := by field_simp
  rw [e] at pl ml
  let l : ℤ := ∑ j ∈ s, a j
  have he : (l : ℝ)=∑ j ∈ s, (a j : ℝ) := by dsimp [l]; push_cast; rfl
  rw [← he] at pl ml
  have lo : k < l := by exact_mod_cast pl
  have hi : l < k+1 := by exact_mod_cast (show (l : ℝ) < (k : ℝ)+1 by linarith only [ml])
  omega

end Sphere4Angles
end

-- Sphere4Grid
section
open scoped BigOperators
namespace Sphere4Grid

structure Triangle (x y : ℝ) where
  u : Fin 3 → ℤ
  v : Fin 3 → ℤ
  w : Fin 3 → ℝ
  nonneg : ∀ i, 0 ≤ w i
  sum_w : ∑ i, w i = 1
  sum_u : ∑ i, w i*(u i : ℝ) = x
  sum_v : ∑ i, w i*(v i : ℝ) = y
  u_width : ∀ i j, u i - u j ≤ 1
  v_width : ∀ i j, v i - v j ≤ 1
  diff_width : ∀ i j, (v i-u i)-(v j-u j) ≤ 1

theorem triangle_exists (x y : ℝ) : Nonempty (Triangle x y) := by
  let a := ⌊x⌋
  let b := ⌊y⌋
  let p := x-(a : ℝ)
  let q := y-(b : ℝ)
  have p0 : 0 ≤ p := sub_nonneg.mpr (Int.floor_le x)
  have q0 : 0 ≤ q := sub_nonneg.mpr (Int.floor_le y)
  have p1 : p ≤ 1 := by
    change x - (⌊x⌋ : ℝ) ≤ 1
    linarith [Int.lt_floor_add_one x]
  have q1 : q ≤ 1 := by
    change y - (⌊y⌋ : ℝ) ≤ 1
    linarith [Int.lt_floor_add_one y]
  by_cases hpq : p ≤ q
  · let u : Fin 3 → ℤ := ![a,a,a+1]
    let v : Fin 3 → ℤ := ![b,b+1,b+1]
    let w : Fin 3 → ℝ := ![1-q,q-p,p]
    refine ⟨⟨u,v,w,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · intro i; fin_cases i <;> simp [w] <;> linarith
    · simp [w, Fin.sum_univ_three] <;> ring
    · simp [w,u,Fin.sum_univ_three] <;> dsimp only [p,q] <;> ring
    · simp [w,v,Fin.sum_univ_three] <;> dsimp only [p,q] <;> ring
    · intro i j; fin_cases i <;> fin_cases j <;> simp [u] <;> omega
    · intro i j; fin_cases i <;> fin_cases j <;> simp [v] <;> omega
    · intro i j; fin_cases i <;> fin_cases j <;> simp [u,v] <;> omega
  · let u : Fin 3 → ℤ := ![a,a+1,a+1]
    let v : Fin 3 → ℤ := ![b,b,b+1]
    let w : Fin 3 → ℝ := ![1-p,p-q,q]
    refine ⟨⟨u,v,w,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · intro i; fin_cases i <;> simp [w] <;> linarith
    · simp [w, Fin.sum_univ_three] <;> ring
    · simp [w,u,Fin.sum_univ_three] <;> dsimp only [p,q] <;> ring
    · simp [w,v,Fin.sum_univ_three] <;> dsimp only [p,q] <;> ring
    · intro i j; fin_cases i <;> fin_cases j <;> simp [u] <;> omega
    · intro i j; fin_cases i <;> fin_cases j <;> simp [v] <;> omega
    · intro i j; fin_cases i <;> fin_cases j <;> simp [u,v] <;> omega

theorem supported_inside_strip {k : ℤ} (w : Fin 3 → ℝ) (a : Fin 3 → ℤ) (x : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i,w i=1)
    (hx : ∑ i,w i*(a i : ℝ)=x) (ha : ∀ i j, a i-a j ≤ 1)
    (hl : (k : ℝ) ≤ x) (hr : x ≤ ((k+1 : ℤ) : ℝ))
    (i : Fin 3) (hi : 0 < w i) : k ≤ a i ∧ a i ≤ k+1 := by
  classical
  have floor_sum (c : ℤ) : ∑ j, w j * (c : ℝ) = c := by rw [← Finset.sum_mul,h1,one_mul]
  constructor
  · by_contra! hz
    have hj (j : Fin 3) : a j ≤ k := by have h := ha j i; omega
    have hs : ∑ j, w j*(a j : ℝ) < ∑ j, w j*(k : ℝ) := by
      apply Finset.sum_lt_sum
      · intro j _
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj j) (hw j)
      · exact ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_left (by exact_mod_cast hz) hi⟩
    rw [hx,floor_sum] at hs
    linarith
  · by_contra! hz
    have hj (j : Fin 3) : k+1 ≤ a j := by have h := ha i j; omega
    have hs : ∑ j, w j*((k+1 : ℤ) : ℝ) < ∑ j, w j*(a j : ℝ) := by
      apply Finset.sum_lt_sum
      · intro j _
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj j) (hw j)
      · exact ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_left (by exact_mod_cast hz) hi⟩
    rw [hx,floor_sum] at hs
    linarith

theorem Triangle.sum_diff {x y : ℝ} (T : Triangle x y) :
    ∑ i,T.w i*((T.v i-T.u i : ℤ) : ℝ)=y-x := by
  simp only [Int.cast_sub,mul_sub,Finset.sum_sub_distrib,T.sum_u,T.sum_v]

theorem grid_variance {k : ℤ} (w : Fin 3 → ℝ) (a : Fin 3 → ℤ) (x : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i,w i=1)
    (hx : ∑ i,w i*(a i : ℝ)=x) (ha : ∀ i j, a i-a j ≤ 1)
    (hl : (k : ℝ) ≤ x) (hr : x ≤ ((k+1 : ℤ) : ℝ)) :
    ∑ i,w i*((a i : ℝ)-x)^2 ≤ 1/4 := by
  have H (i : Fin 3) : w i*((a i : ℝ)-x)^2 =
      w i*((2*(k : ℝ)+1-2*x)*(a i : ℝ)+x^2-(k : ℝ)*((k : ℝ)+1)) := by
    by_cases hi : w i=0
    · simp [hi]
    · obtain ⟨h₁,h₂⟩ := supported_inside_strip w a x hw h1 hx ha hl hr i
        (lt_of_le_of_ne (hw i) (Ne.symm hi))
      have he : a i=k ∨ a i=k+1 := by omega
      rcases he with h|h <;> rw [h] <;> push_cast <;> ring
  have e (i : Fin 3) : w i*((a i : ℝ)-x)^2 =
      (2*(k : ℝ)+1-2*x)*(w i*(a i : ℝ))+
      w i*(x^2-(k : ℝ)*((k : ℝ)+1)) := by rw [H]; ring
  simp only [e,Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,hx,h1,one_mul]
  nlinarith only [sq_nonneg (x-(k : ℝ)-1/2)]

theorem weighted_abs_cross (w a b : Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : (∑ i,w i*(a i)^2) ≤ 1/4) (hb : (∑ i,w i*(b i)^2) ≤ 1/4) :
    ∑ i,w i*|a i*b i| ≤ 1/4 := by
  have he (i : Fin 3) : w i*|a i*b i| ≤ w i*((a i)^2+(b i)^2)/2 := by
    have le : |a i*b i| ≤ ((a i)^2+(b i)^2)/2 := by
      rw [abs_mul]
      nlinarith only [sq_nonneg (|a i|-|b i|),sq_abs (a i),sq_abs (b i)]
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left le (hw i)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  simp only [div_eq_mul_inv, mul_add, ← Finset.sum_mul,Finset.sum_add_distrib] at h
  linarith only [h,ha,hb]

theorem interpolation_bound (w val : Fin 3 → ℝ) (value : ℝ)
    (D : Fin 3 → Fin 3 → ℝ) (grad : Fin 3 → ℝ) (B : Fin 3 → Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i,w i=1)
    (hm : ∀ j, ∑ i,w i*D i j=0)
    (hv : ∀ j, (∑ i,w i*(D i j)^2)≤1/4)
    (hb : ∀ j k, 0 ≤ B j k)
    (rem : ∀ i, |val i-value-∑ j, grad j*D i j| ≤
      (∑ j,∑ k, B j k*|D i j*D i k|)/2) :
    |(∑ i,w i*val i)-value| ≤ (∑ j,∑ k,B j k)/8 := by
  let E (i : Fin 3) := val i-value-∑ j, grad j*D i j
  have hE : (∑ i,w i*E i)=(∑ i,w i*val i)-value := by
    have e (i : Fin 3) : w i*E i=w i*val i-w i*value-∑ j,grad j*(w i*D i j) := by
      simp only [E,mul_sub,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [e,Finset.sum_sub_distrib, ← Finset.sum_mul,h1,one_mul]
    rw [Finset.sum_comm (f := fun i j => grad j*(w i*D i j))]
    simp only [← Finset.mul_sum,hm,mul_zero,Finset.sum_const_zero,sub_zero]
  have ha : |∑ i,w i*E i| ≤ ∑ i,w i*|E i| := by
    simpa only [abs_mul,abs_of_nonneg (hw _)] using Finset.abs_sum_le_sum_abs (fun i => w i*E i) Finset.univ
  have hR : (∑ i,w i*|E i|) ≤ (∑ i,w i*(∑ j,∑ k,B j k*|D i j*D i k|)/2) :=
    Finset.sum_le_sum fun i _ => by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (rem i) (hw i)
  have hh : (∑ i,w i*(∑ j,∑ k,B j k*|D i j*D i k|)/2) ≤ (∑ j,∑ k,B j k)/8 := by
    have e (i : Fin 3) : w i*(∑ j,∑ k,B j k*|D i j*D i k|)/2 =
        (∑ j,∑ k,B j k*(w i*|D i j*D i k|))/2 := by
      simp only [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    simp only [e,div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_comm (f := fun i j => ∑ k, B j k*(w i*|D i j*D i k|))]
    have e' (j : Fin 3) : (∑ i,∑ k,B j k*(w i*|D i j*D i k|)) =
        ∑ k,B j k*(∑ i,w i*|D i j*D i k|) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
    simp only [e']
    have ht : (∑ j,∑ k,B j k*(∑ i,w i*|D i j*D i k|)) ≤ ∑ j,∑ k,B j k*(1/4) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (weighted_abs_cross w (fun i => D i j) (fun i => D i k) hw (hv j) (hv k)) (hb j k)
    simp only [← Finset.sum_mul] at ht
    linarith only [ht]
  rw [← hE]
  exact ha.trans (hR.trans hh)

theorem positive_from_support (w f : Fin 3 → ℝ) (budget trueValue : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i,w i=1)
    (hval : ∀ i, 0 < w i → budget < f i)
    (hr : |(∑ i,w i*f i) - trueValue| ≤ budget) :
    0 < trueValue := by
  have hex : ∃ i, 0 < w i := by
    by_contra! h
    have hz i : w i=0 := le_antisymm (h i) (hw i)
    simp only [hz,Finset.sum_const_zero] at h1
    norm_num at h1
  obtain ⟨i,hi⟩ := hex
  have ht : (∑ j,w j*budget) < ∑ j,w j*f j := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj : 0< w j
      · exact mul_le_mul_of_nonneg_left (hval j hj).le (hw j)
      · have hz : w j=0 := le_antisymm (le_of_not_gt hj) (hw j)
        simp only [hz,zero_mul,le_refl]
    · exact ⟨i,Finset.mem_univ i,mul_lt_mul_of_pos_left (hval i hi) hi⟩
  rw [←Finset.sum_mul,h1,one_mul] at ht
  have hR := (abs_le.mp hr).2
  linarith only [ht,hR]

noncomputable def Triangle.err {x y : ℝ} (T : Triangle x y) (i j : Fin 3) : ℝ :=
  (![ (T.v i:ℝ)-y, ((T.v i-T.u i : ℤ):ℝ)-(y-x), (T.u i:ℝ)-x ] : Fin 3 → ℝ) j

theorem Triangle.err_mean {x y : ℝ} (T : Triangle x y) (j : Fin 3) :
    ∑ i,T.w i * T.err i j=0 := by
  fin_cases j <;> simp [Triangle.err,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,T.sum_w,T.sum_u,T.sum_v,T.sum_diff]

theorem Triangle.err_variance {x y : ℝ} (T : Triangle x y) (j : Fin 3) :
    ∑ i,T.w i*(T.err i j)^2 ≤ 1/4 := by
  fin_cases j
  · exact grid_variance T.w T.v y T.nonneg T.sum_w T.sum_v T.v_width (Int.floor_le y)
      (by push_cast; exact (Int.lt_floor_add_one y).le)
  · exact grid_variance T.w (fun i=>T.v i-T.u i) (y-x) T.nonneg T.sum_w T.sum_diff
      T.diff_width (Int.floor_le (y-x)) (by push_cast; exact (Int.lt_floor_add_one (y-x)).le)
  · exact grid_variance T.w T.u x T.nonneg T.sum_w T.sum_u T.u_width (Int.floor_le x)
      (by push_cast; exact (Int.lt_floor_add_one x).le)

end Sphere4Grid
end

-- Sphere4Packed
section
namespace Sphere4Packed

def pack (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => 2^w * pack w n (fun i => f (i+1)) + f 0

def square (w n : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  pack (w*n) n (fun i => pack w n (f i))

theorem pack_lt {w n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2^w) :
    pack w n f < 2^(w*n) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h0 := h 0 (Nat.zero_lt_succ _)
    have h1 := ih (f := fun i => f (i+1)) (fun i hi => h _ (Nat.succ_lt_succ hi))
    rw [pack, Nat.mul_succ, pow_add, Nat.mul_comm (2^(w*n))]
    exact lt_of_lt_of_le (Nat.add_lt_add_left h0 _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1)

theorem bit_pack {w n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2^w)
    {i r : ℕ} (hi : i < n) (hr : r < w) :
    (pack w n f).testBit (w*i+r) = (f i).testBit r := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [pack,Nat.testBit_two_pow_mul_add _ (h 0 (Nat.zero_lt_succ _))]
    cases i with
    | zero => simp [hr]
    | succ i =>
      have he : w*(i+1)+r = w*i+r+w := by ring
      rw [he,if_neg (by omega),Nat.add_sub_cancel]
      exact ih (f := fun i => f (i+1)) (fun i hi => h _ (Nat.succ_lt_succ hi))
        (Nat.lt_of_succ_lt_succ hi)

theorem bit_square {w n : ℕ} {f : ℕ → ℕ → ℕ}
    (h : ∀ i < n, ∀ j < n, f i j < 2^w)
    {i j r : ℕ} (hi : i < n) (hj : j < n) (hr : r < w) :
    (square w n f).testBit (w*n*i+(w*j+r)) = (f i j).testBit r := by
  have hr' : w*j+r < w*n := lt_of_lt_of_le (Nat.add_lt_add_left hr _)
    (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj)
  unfold square
  rw [bit_pack (fun i h' => pack_lt (h i h')) hi hr',bit_pack (h i hi) hj hr]

theorem pack_add (w n : ℕ) (f g : ℕ → ℕ) :
    pack w n f + pack w n g = pack w n (fun k => f k + g k) := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [← ih (fun k => f (k+1)) (fun k => g (k+1))]
    ring

theorem pack_scale (w n a : ℕ) (f : ℕ → ℕ) :
    a * pack w n f = pack w n (fun k => a*f k) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [← ih (fun k => f (k+1))]
    ring

theorem pack_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    pack w n f = pack w n g := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack,ih (fun i hi => h (i+1) (Nat.succ_lt_succ hi)),h 0 (by omega)]

theorem square_add (w n : ℕ) (f g : ℕ → ℕ → ℕ) :
    square w n f + square w n g = square w n (fun i j => f i j + g i j) := by
  simp only [square,pack_add]

theorem square_scale (w n a : ℕ) (f : ℕ → ℕ → ℕ) :
    a * square w n f = square w n (fun i j => a*f i j) := by
  simp only [square,pack_scale]

theorem square_congr {w n : ℕ} {f g : ℕ → ℕ → ℕ}
    (h : ∀ i < n, ∀ j < n, f i j = g i j) :
    square w n f = square w n g :=
  pack_congr fun i hi => pack_congr (h i hi)

theorem square_outer (w n : ℕ) (f g : ℕ → ℕ) :
    pack (w*n) n f * pack w n g = square w n (fun i j => f i * g j) := by
  rw [Nat.mul_comm,pack_scale]
  apply pack_congr
  intro i _
  rw [Nat.mul_comm,pack_scale]

def diagMask (t k : ℕ) := pack ((t+1)*(k+1)) k (fun _ => 2^t)

def bias (t k : ℕ) := square (t+1) k (fun _ _ => 2^t)

def diagCert (t k left right U V : ℕ) : Bool :=
  let mask := diagMask t k &&& (2^t * (U * V))
  (mask &&& (bias t k + left - right)) == mask

theorem test_diag {t k i : ℕ} (hi : i < k) :
    (diagMask t k).testBit ((t+1)*k*i+((t+1)*i+t)) = true := by
  have hn : t < (t+1)*(k+1) := by rw [Nat.mul_succ]; omega
  have hp : 2^t < (2 : ℕ)^((t+1)*(k+1)) :=
    Nat.pow_lt_pow_right (by decide) hn
  unfold diagMask
  rw [show (t+1)*k*i+((t+1)*i+t) = (t+1)*(k+1)*i+t by ring,
    bit_pack (fun _ _ => hp) hi hn]
  exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (le_refl _)
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t))

theorem diagCert_sound {t k : ℕ} {f g : ℕ → ℕ → ℕ} {u v : ℕ → ℕ}
    (hu : ∀ i < k, u i ≤ 1) (hv : ∀ i < k, v i ≤ 1)
    (hf : ∀ i < k, ∀ j < k, f i j < 2^t)
    (hg : ∀ i < k, ∀ j < k, g i j < 2^t)
    (cert : diagCert t k (square (t+1) k f) (square (t+1) k g)
      (pack ((t+1)*k) k u) (pack (t+1) k v) = true)
    (i : ℕ) (hi : i < k) (hui : u i = 1) (hvi : v i = 1) :
    g i i ≤ f i i := by
  let F := fun i j => 2^t + f i j - g i j
  have hF : ∀ i < k, ∀ j < k, F i j < 2^(t+1) := by
    intro i hi j hj
    have h := hf i hi j hj
    dsimp [F]
    rw [pow_succ]
    omega
  have e : bias t k + square (t+1) k f = square (t+1) k F + square (t+1) k g := by
    unfold bias
    rw [square_add,square_add]
    apply square_congr
    intro i hi j hj
    have h := hg i hi j hj
    dsimp [F]
    omega
  have hp : 2^t < (2:ℕ)^(t+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t)
  have hM : ∀ i < k, ∀ j < k, 2^t * (u i * v j) < 2^(t+1) := by
    intro i hi j hj
    have h := Nat.mul_le_mul (hu i hi) (hv j hj)
    have hh : 2^t * (u i * v j) ≤ 2^t := by simpa using Nat.mul_le_mul_left (2^t) h
    exact lt_of_le_of_lt hh hp
  unfold diagCert at cert
  simp only [beq_iff_eq, square_outer, square_scale, e, Nat.add_sub_cancel] at cert
  have h := congrArg (fun q : ℕ => q.testBit ((t+1)*k*i+((t+1)*i+t))) cert
  simp only [Nat.testBit_and, test_diag hi, bit_square hM hi hi (Nat.lt_succ_self t),
    hui,hvi,Nat.mul_one, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (le_refl _) hp,
    bit_square hF hi hi (Nat.lt_succ_self t), Bool.true_and] at h
  have hh := Nat.ge_two_pow_of_testBit h
  have hh' := hg i hi i hi
  dsimp [F] at hh
  omega

theorem pack_zero (w n : ℕ) : pack w n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack,ih,mul_zero,add_zero]

theorem square_zero (w n : ℕ) : square w n (fun _ _ => 0) = 0 := by
  simp only [square, pack_zero]

theorem square_sum {I : Type*} (s : Finset I) (w n : ℕ) (f : I → ℕ → ℕ → ℕ) :
    (∑ a ∈ s, square w n (f a)) = square w n (fun i j => ∑ a ∈ s, f a i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [square_zero]
  | @insert a s h ih => simp only [Finset.sum_insert h,ih,square_add]

theorem bilinear_pack {I : Type*} (s : Finset I) (w n : ℕ) (a : I → ℕ)
    (f g : I → ℕ → ℕ) :
    (∑ l ∈ s, a l * (pack (w*n) n (f l) * pack w n (g l))) =
      square w n (fun i j => ∑ l ∈ s, a l * (f l i * g l j)) := by
  simp only [square_outer,square_scale,square_sum]

abbrev Poly := List (ℤ × ℕ × ℕ)

def evalNat (neg : Bool) (x y : ℕ → ℕ) : Poly → ℕ
  | [] => 0
  | (z,a,b)::p => (if neg then -z else z).toNat * (x a * y b) + evalNat neg x y p

def evalInt (x y : ℕ → ℕ) : Poly → ℤ
  | [] => 0
  | (z,a,b)::p => z * ((x a:ℤ) * (y b:ℤ)) + evalInt x y p

theorem evalInt_eq (x y : ℕ → ℕ) (p : Poly) :
    evalInt x y p = (evalNat false x y p:ℤ) - (evalNat true x y p:ℤ) := by
  induction p with
  | nil => simp [evalNat,evalInt]
  | cons head p ih =>
    obtain ⟨z,a,b⟩ := head
    have hz : (z.toNat:ℤ) - ((-z).toNat:ℤ) = z := by omega
    simp only [evalInt,evalNat,ih,↓reduceIte,Bool.false_eq_true,Int.natCast_add,Int.natCast_mul]
    linear_combination -((x a : ℤ)*(y b:ℤ))*hz

theorem evalNat_mono {x y X Y : ℕ → ℕ} (hx : ∀ i, x i ≤ X i) (hy : ∀ i, y i ≤ Y i)
    (neg : Bool) (p : Poly) : evalNat neg x y p ≤ evalNat neg X Y p := by
  induction p with
  | nil => rfl
  | cons head p ih =>
    obtain ⟨z,a,b⟩ := head
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hx a) (hy b))) ih

theorem eval_pack (t k : ℕ) (neg : Bool) (x y : ℕ → ℕ → ℕ) (p : Poly) :
    evalNat neg (fun a => pack (t*k) k (fun i => x i a)) (fun b => pack t k (fun j => y j b)) p =
      square t k (fun i j => evalNat neg (x i) (y j) p) := by
  induction p with
  | nil => simp [evalNat,square_zero]
  | cons head p ih =>
    obtain ⟨z,a,b⟩ := head
    simp only [evalNat,ih, square_outer,square_scale,square_add]

def bound (t : ℕ) (X Y : ℕ → ℕ) (p : Poly) : Bool :=
  decide (evalNat false X Y p < 2^t ∧ evalNat true X Y p < 2^t)

def evalCheck (t k U V : ℕ) (A B : ℕ → ℕ) (p : Poly) : Bool :=
  diagCert t k (evalNat false A B p) (evalNat true A B p) U V

theorem lane_sound {t k : ℕ} {p : Poly} {x y : ℕ → ℕ → ℕ} {u v X Y : ℕ → ℕ}
    (hu : ∀ i < k, u i ≤ 1) (hv : ∀ i < k, v i ≤ 1)
    (hx : ∀ i < k, ∀ a, x i a ≤ X a)
    (hy : ∀ i < k, ∀ b, y i b ≤ Y b)
    (hb : bound t X Y p = true)
    (hc : evalCheck t k (pack ((t+1)*k) k u) (pack (t+1) k v)
      (fun a => pack ((t+1)*k) k (fun i => x i a))
      (fun b => pack (t+1) k (fun j => y j b)) p = true)
    (i : ℕ) (hi : i < k) (hui : u i = 1) (hvi : v i = 1) :
    0 ≤ evalInt (x i) (y i) p := by
  unfold bound at hb
  have hb' := of_decide_eq_true hb
  unfold evalCheck at hc
  rw [eval_pack _ _ false x y,eval_pack _ _ true x y] at hc
  have ht := diagCert_sound hu hv
    (f := fun i j => evalNat false (x i) (y j) p)
    (g := fun i j => evalNat true (x i) (y j) p)
    (fun i hi j hj => lt_of_le_of_lt (evalNat_mono (hx i hi) (hy j hj) _ _) hb'.1)
    (fun i hi j hj => lt_of_le_of_lt (evalNat_mono (hx i hi) (hy j hj) _ _) hb'.2)
    hc i hi hui hvi
  rw [evalInt_eq]
  omega

end Sphere4Packed
end

-- Sphere4SmallTrimAnalytic
section
namespace Sphere4D7Error
def Q : ℤ := 1000000000000
def bit (b : Bool) : ℤ := if b then 1 else 0
end Sphere4D7Error

namespace Sphere4D7Interp
def sg (s : Bool) : ℝ := if s then -1 else 1

theorem abs_sg (s : Bool) : |sg s| = 1 := by cases s <;> norm_num [sg]
end Sphere4D7Interp

namespace Sphere4D7Diff
noncomputable def seg (a b t : ℝ) : ℝ := a + b*t

theorem seg_deriv (a b t : ℝ) : HasDerivAt (seg a b) b t := by
  have h := ((hasDerivAt_id t).const_mul b).const_add a
  rw [mul_one] at h
  exact h

theorem taylor01 {f D E : ℝ → ℝ} {C : ℝ}
    (hD : ∀ t, HasDerivAt f (D t) t) (hE : ∀ t, HasDerivAt D (E t) t)
    (hC : ∀ t, |E t|≤ C) : |f 1 - f 0 - D 0| ≤ C/2 := by
  have upper {f D E : ℝ → ℝ}
      (hD : ∀ t, HasDerivAt f (D t) t) (hE : ∀ t, HasDerivAt D (E t) t)
      (h : ∀ t, E t ≤ C) : f 1 - f 0 - D 0 ≤ C/2 := by
    let F : ℝ → ℝ := fun t => C*t^2/2-f t+D 0*t
    let G : ℝ → ℝ := fun t => C*t-D t+D 0
    have hF (t : ℝ) : HasDerivAt F (G t) t := by
      have h₁ := (((hasDerivAt_id t).pow 2).const_mul C).div_const 2
      have h₂ := (hasDerivAt_id t).const_mul (D 0)
      have hh := (h₁.sub (hD t)).add h₂
      change HasDerivAt F _ t at hh
      suffices he : G t = C*(2*t^(2-1)*1)/2-D t+D 0*1 by rw [he]; exact hh
      dsimp [G]
      ring
    have hG (t : ℝ) : HasDerivAt G (C-E t) t := by
      have hh := (((hasDerivAt_id t).const_mul C).sub (hE t)).add_const (D 0)
      rw [mul_one] at hh
      exact hh
    have hm : Monotone G := monotone_of_hasDerivAt_nonneg hG (fun t => sub_nonneg.mpr (h t))
    have hG0 : G 0=0 := by simp [G]
    have hg (t : ℝ) (ht : t ∈ interior (Set.Icc (0:ℝ) 1)) : 0≤ G t := by
      have ht' : t∈Set.Icc (0:ℝ) 1 := interior_subset ht
      simpa only [hG0] using hm ht'.1
    have hFm : MonotoneOn F (Set.Icc (0:ℝ) 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (fun t _ => (hF t).continuousAt.continuousWithinAt)
        (fun t _ => (hF t).hasDerivWithinAt) hg
    have hf := hFm (show (0:ℝ)∈Set.Icc 0 1 by norm_num)
      (show (1:ℝ)∈Set.Icc 0 1 by norm_num) (by norm_num)
    dsimp [F] at hf
    linarith only [hf]
  apply abs_le.mpr
  refine ⟨?_, upper hD hE (fun t => (abs_le.mp (hC t)).2)⟩
  have hn := upper (f:=fun t => -f t) (D:=fun t => -D t) (E:=fun t => -E t)
    (fun t => (hD t).neg) (fun t => (hE t).neg) (fun t => neg_le_of_neg_le (abs_le.mp (hC t)).1)
  linarith only [hn]
end Sphere4D7Diff
end

-- Sphere4TrimCore
section
namespace Sphere4D7Core
open Sphere4Packed
def Q : ℤ := 1000000000000
def bit (b : Bool) : ℤ := if b then 1 else 0
def sign (b : Bool) (k : ℕ) : ℤ := if b && k%2==1 then -1 else 1

def lim (i : ℕ) : ℕ := if i ≤ 4 then 8000000000000 else 1
def binary (m h : ℕ) := (m >>> h) % 2

def spread (w d x : ℕ) : ℕ :=
  let x := (x ||| (x <<< (8*(d-w)))) &&& (((2^(8*w)-1)*((2^(16*d)-1)/(2^(8*d)-1))))
  let x := (x ||| (x <<< (4*(d-w)))) &&& (((2^(4*w)-1)*((2^(16*d)-1)/(2^(4*d)-1))))
  let x := (x ||| (x <<< (2*(d-w)))) &&& (((2^(2*w)-1)*((2^(16*d)-1)/(2^(2*d)-1))))
  let x := (x ||| (x <<< (1*(d-w)))) &&& (((2^(1*w)-1)*((2^(16*d)-1)/(2^(1*d)-1))))
  x

def pad : ℕ := ((2^37120-1)/(2^145-1))*2^144
def diag : ℕ := ((2^39440-1)/(2^2465-1))*2^144

def diag_fast : diag = diagMask 144 16 := by decide +kernel
theorem pad_fast : pad = bias 144 16 := by decide +kernel

end Sphere4D7Core
end

-- Sphere4SmallTable
section
namespace Sphere4SmallTable

def radius (five : Bool) : Nat := if five then 90 else 144
def period (five : Bool) : Nat := 2 * radius five

def packed (five s : Bool) (i : Nat) : Nat :=
  match five,s,i with
  | false, false, 1 => 0x716f1110001c5327d20003f9afdd400070c44cf6000af954e54000fbc5c300001550058e2001bae43c270022d06c4e6002aaf5311500334365c32003c84c67ed00466b64ba30050ef142f2005c07a16520067ace3acd0073d6cc82800807d74631008d9925354009b226276a00a911ef63000b760d353f00c6085c94300d50221e2c00e44802dde00f3d42788b0103a0ff1910113a93e3650123e7dccb7013458138a50144f5593890155bb5fdae0166a611cf40177b18ee330188da29710019a1c638bb01ab74ec40101bce09ceea01ce5c76c2a01dfe5a047001f179631af02031529c630214b67dad802265b0525a02380081a520249a4ce139025b45dd33f026ce1b82aa027e767d1c70290025de5202a1839ee5302b2f895e4302c45fa907302d5b74dd9b02e6fe0867c02f8326a6860309531276e031a5eab5a3032b53eb594033c31939b5034cf66f93b035da15477b036e3120be4037ea4bba8e038efb14d43039f3323d1003af4be7c3f03bf44670c003cf1baeef403ded0d34d003ee62ee55c03fdd120479040d1a8f2f8041c3e66aeb042b3bd7c40043a121898e0448c064521045745fae2f0465a220e420473d41f6cf0481db43ef5048fb6e015c049d6649a4004aae8da59a04b83defd6204c564eb7fc04d25d326ac04df262d43504ebbf4838404f827f2e7905045fa04b8051065c6a9d051c39df8340527db6784c053349de78d053e84c73ac05498ba7aa105545e089eb055efb75de80569637e12c057395b2bed057d91a8370058756f598a0590e534c1b059a3c024a005a35afd7c005ac41c84eb05b4f0075f605bd6561ec005c5a181ce405cda41376605d56cc5e6a05dcfb4aaf105e44f55e9905eb689e35f05f246dcb6805f8e9cd0d105ff512d57706057cbe2cf060b6c429ba06111f8025e0616963ec01061bd048ce70620cd6b23406258d74fcc062a1038038062e558849006325d3c4610636272cd960639b335469063d013334e06401106ae10642e2921d9064575ba4fc0647ca6670e0649e0800c8064bb7f30d1064d50adbaf064eaaa0bc5064fc5bf14b0650a1fe24606513f55a8606519dbfba20651bd38cf606519dbfba206513f55a860650a1fe246064fc5bf14b064eaaa0bc5064d50adbaf064bb7f30d10649e0800c80647ca6670e064575ba4fc0642e2921d906401106ae1063d013334e0639b3354690636272cd9606325d3c461062e5588490062a103803806258d74fcc0620cd6b234061bd048ce70616963ec0106111f8025e060b6c429ba06057cbe2cf05ff512d57705f8e9cd0d105f246dcb6805eb689e35f05e44f55e9905dcfb4aaf105d56cc5e6a05cda41376605c5a181ce405bd6561ec005b4f0075f605ac41c84eb05a35afd7c0059a3c024a00590e534c1b058756f598a057d91a8370057395b2bed0569637e12c055efb75de805545e089eb05498ba7aa1053e84c73ac053349de78d0527db6784c051c39df834051065c6a9d05045fa04b804f827f2e7904ebbf4838404df262d43504d25d326ac04c564eb7fc04b83defd6204aae8da59a049d6649a40048fb6e015c0481db43ef50473d41f6cf0465a220e42045745fae2f0448c064521043a121898e042b3bd7c40041c3e66aeb040d1a8f2f803fdd12047903ee62ee55c03ded0d34d003cf1baeef403bf44670c003af4be7c3f039f3323d10038efb14d43037ea4bba8e036e3120be4035da15477b034cf66f93b033c31939b5032b53eb594031a5eab5a30309531276e02f8326a68602e6fe0867c02d5b74dd9b02c45fa907302b2f895e4302a1839ee530290025de52027e767d1c7026ce1b82aa025b45dd33f0249a4ce13902380081a5202265b0525a0214b67dad802031529c6301f179631af01dfe5a047001ce5c76c2a01bce09ceea01ab74ec401019a1c638bb0188da297100177b18ee330166a611cf40155bb5fdae0144f559389013458138a50123e7dccb70113a93e3650103a0ff19100f3d42788b00e44802dde00d50221e2c00c6085c94300b760d353f00a911ef630009b226276a008d992535400807d746310073d6cc8280067ace3acd005c07a16520050ef142f200466b64ba3003c84c67ed00334365c32002aaf531150022d06c4e6001bae43c27001550058e2000fbc5c300000af954e5400070c44cf60003f9afdd40001c5327d20000716f11100000000000
  | false, false, 2 => 0x3744000000372220000011603e00000369dc70000084695c0000110416100001f36d54000034a786a0000534a2c500007d34eac0000b496e910000fbaf834000154c602c0001c22208a00024604c2c0002e2a2fbe00039a200b700046e899f5000561d4557000675d91580007ac53181000906de866000a86f7a00000c2dfa505000dfd2223e000ff58a89e0012182f54d001465ed6b30016df839dc00198593988001c58a2e7a001f591c0730022874f7b00025e374e7300296dac283002d25fe66c00310c5f24f003520ad447003962b403d003dd22bf2200426ebbd92004737f99dc004c2d6b16600514e86d7800569ab4f70005c114fc680061b1a484d00677af4072006d6c735a40073854c5d10079c49e5330080297e7180086b2f864e008d600ed2f00942fbbd55009b20f170400a2329a04d00a96398be700b0b2c9fcc00b81f03b9c00bfa715ec600c749cae8400cf05e7ba400d6da2c82500dec554cb200e6c617deb00eedb2919a00f703383bb00ff3cf1b6c010786fefbf010fe006c70011846ad6820120b9950ca0129375e0580131bea70d8013a4e0d8d50142e42ddf0014b7fa390001541f09a22015cc0facbb01656411b69016e06e93df0176a81cabb017f4647f4a0187e007f37019073faa39019900bf5ab01a184f701301a9ff444ab01b26e4beca01bad0b4d4e01c325285f301cb6a528a001d39ee22a501dbc1891ea01e3d0fc81c01ebcbf4dbd01f3b12e53601fb7f68dd2020335686b1020ad1f51ae021253db6330219b9ec406022102fd60502282de94d5022f398f980023624d500d023ceea3a04024395eb0e2024a19a0886025078bf1870256b247b84025cc54175e0262b0b9963026873c3b72026e0d79f0802737cfcf3d0278c1742b6027dda0dd880282c5ff30302878484775028c14e11d90290765fd780294a852b730298aa13449029c7b0293d02a01a895b602a3881808802a6c326d3202a9cb35d0202ac9fcd02e02af407c6dd02b1acdc21602b3e48c4a402b5e7353e902b7b48789b02b94c3bf7002baae139bb02bbd9d7df102bccf5a82402bd8e75a6502be170bd1602be6907f2b02be845d65802be6907f2b02be170bd1602bd8e75a6502bccf5a82402bbd9d7df102baae139bb02b94c3bf7002b7b48789b02b5e7353e902b3e48c4a402b1acdc21602af407c6dd02ac9fcd02e02a9cb35d0202a6c326d3202a3881808802a01a895b6029c7b0293d0298aa134490294a852b730290765fd78028c14e11d9028784847750282c5ff303027dda0dd880278c1742b602737cfcf3d026e0d79f08026873c3b720262b0b9963025cc54175e0256b247b84025078bf187024a19a0886024395eb0e2023ceea3a04023624d500d022f398f98002282de94d5022102fd6050219b9ec406021253db633020ad1f51ae020335686b101fb7f68dd201f3b12e53601ebcbf4dbd01e3d0fc81c01dbc1891ea01d39ee22a501cb6a528a001c325285f301bad0b4d4e01b26e4beca01a9ff444ab01a184f7013019900bf5ab019073faa390187e007f37017f4647f4a0176a81cabb016e06e93df01656411b69015cc0facbb01541f09a22014b7fa39000142e42ddf0013a4e0d8d50131bea70d80129375e0580120b9950ca011846ad682010fe006c70010786fefbf00ff3cf1b6c00f703383bb00eedb2919a00e6c617deb00dec554cb200d6da2c82500cf05e7ba400c749cae8400bfa715ec600b81f03b9c00b0b2c9fcc00a96398be700a2329a04d009b20f170400942fbbd55008d600ed2f0086b2f864e0080297e7180079c49e5330073854c5d1006d6c735a400677af40720061b1a484d005c114fc6800569ab4f7000514e86d78004c2d6b166004737f99dc00426ebbd92003dd22bf22003962b403d003520ad44700310c5f24f002d25fe66c00296dac2830025e374e730022874f7b0001f591c073001c58a2e7a001985939880016df839dc001465ed6b30012182f54d000ff58a89e000dfd2223e000c2dfa505000a86f7a00000906de8660007ac53181000675d9158000561d455700046e899f500039a200b70002e2a2fbe00024604c2c0001c22208a000154c602c0000fbaf8340000b496e9100007d34eac0000534a2c5000034a786a00001f36d54000011041610000084695c00000369dc70000011603e000000372220000000374400000000000
  | false, false, 3 => 0x20000000006b000000004bf00000001a74000000063db000000126680000002db750000006428d000000c74360000016f4440000027c2d900000416b6700000671117000009c785300000e60d350000148e6db00001cac7c100002721b490000345f0bd000044df42100005926521000071c0c7400008f430100000b2486690000db7291600010b68709000142d5698000182687830001cad351300021cc9884000278ffbbd0002e02ac73000352fefc70003d22f66200045e6d11a0004f8666270005a0c66e20006583461400071f52ed60007f6bfbfa0008df12ffe0009d8ded84000ae4af052000c03086c7000d3468bd6000e7946172000fd20eb6900113f28abe0012c0f1959001457be635001603db1e20017c58ab7300199d06dc4001b8a7fd22001d8e1c546001fa7f97aa0021d82aa2b00241eb960a00267ba57270028eee4b9e002b786339d002e18031900030cd9ca84003398fe6df003679ed34d003970241f2003c7b54bdf003f9b272bb0042cf3a2b10046172348a0049726f00f004ce0a0e9300506133dba0053f39a26a0057973dbf4005b4b8076d005f0fbc32b0062e3432740066c560159006ab5568b5006eb2632510072bbbbd320076d090203007af0097a8007f194b7ea00834b744430087859cac2008bc6d8b1200900e37b8d00945ac4e700098ab8771a009cff82f6700a155b7d1400a5ad2373300aa04c0bb100ae5b884e200b2b070f1800b7026fe4200bb507938f00bf998031600c3dc7797e00c818521ad00cc4c02a6700d0767cbfa00d496b4dd600d8aba0c2c00dcb437d7500e0af737fa00e49c4f74900e879ca1a000ec46e4d4500f002a45cd00f3ac1114f00f7423758900fac427ce200fe30f7b5e010187c13760104c7a3ad40107efc3ef1010aff4c999010df56e54e0110d1601880113925f6d4011637b0ad40118c09f417011b2c7ddc9011d7aa6b3f011faa7bb5e0121bb66bd40123acd9c2a01257e4f0a801272f495150128bf53f3f012a2e03161012b7af3c52012ca5cc18e012dae3b505012e93f9ec6012f56c9c6f012ff676273013072d3d2e0130cbc11c201310125ecd013112f3cdf01310125ecd0130cbc11c2013072d3d2e012ff676273012f56c9c6f012e93f9ec6012dae3b505012ca5cc18e012b7af3c52012a2e031610128bf53f3f01272f4951501257e4f0a80123acd9c2a0121bb66bd4011faa7bb5e011d7aa6b3f011b2c7ddc90118c09f417011637b0ad40113925f6d40110d160188010df56e54e010aff4c9990107efc3ef10104c7a3ad4010187c137600fe30f7b5e00fac427ce200f7423758900f3ac1114f00f002a45cd00ec46e4d4500e879ca1a000e49c4f74900e0af737fa00dcb437d7500d8aba0c2c00d496b4dd600d0767cbfa00cc4c02a6700c818521ad00c3dc7797e00bf998031600bb507938f00b7026fe4200b2b070f1800ae5b884e200aa04c0bb100a5ad2373300a155b7d14009cff82f670098ab8771a00945ac4e7000900e37b8d008bc6d8b120087859cac200834b74443007f194b7ea007af0097a80076d0902030072bbbbd32006eb263251006ab5568b50066c5601590062e343274005f0fbc32b005b4b8076d0057973dbf40053f39a26a00506133dba004ce0a0e930049726f00f0046172348a0042cf3a2b1003f9b272bb003c7b54bdf003970241f2003679ed34d003398fe6df0030cd9ca84002e1803190002b786339d0028eee4b9e00267ba572700241eb960a0021d82aa2b001fa7f97aa001d8e1c546001b8a7fd2200199d06dc40017c58ab73001603db1e2001457be6350012c0f195900113f28abe000fd20eb69000e7946172000d3468bd6000c03086c7000ae4af0520009d8ded840008df12ffe0007f6bfbfa00071f52ed6000658346140005a0c66e20004f86662700045e6d11a0003d22f662000352fefc70002e02ac73000278ffbbd00021cc98840001cad351300018268783000142d569800010b687090000db729160000b24866900008f43010000071c0c7400005926521000044df4210000345f0bd00002721b4900001cac7c10000148e6db00000e60d35000009c78530000067111700000416b670000027c2d90000016f444000000c74360000006428d0000002db7500000012668000000063db00000001a74000000004bf0000000006b0000000000200000000000
  | false, false, 4 => 0x10000000000d0000000004b0000000013e0000000042f00000000be800000001dcc0000000435500000008c12000000110110000001f2c30000003663f0000005aee700000092744000000e441300000159860000001fd9a0000002de3a70000040bc70000005997a00000079d9b300000a31ac000000d728e100001180a140000167fdb300001c97d6d000023f3dbd00002cc2df1000037377b300004387e20000051edc70000062a6433000075f1b2a00008c138bd0000a5523260000c1f6c390000e24cded000106a269f00012f4751200015c8d43d00018ec76e50001c64a30e0002036ad460002467f3cf00028fdd9b40002dfdc1ca000336d099f000395104610003faef5c5000468c0cea0004ded5f4500055d7e3930005e506ce0000675ba59800070fe0ab40007b3be70300086194e8a000919a1a0f0009dc1e2bf000aa93fe00000b8137974000c6431720000d52549c7000e4bc317c000f5099864001060eefb000117cd4cd40012a4566f60013d77949b0015163c98f001660995150017b68204d001917e2ce3001a84a1400001bfc9c57a001d7fac74a001f0da35490020a64c12b0022496b2c40023f6be8890025adfd85d00276ed909e002938fb970002b0c0964e002ce7a07dd002ecb58df70030b6c49fe0032a9701620034a2e20680036a29bd2c0038a819ad5003ab2d2d02003cc239b6e003ed5bc5bc0040ecc4780004306b7c69004522f849c004740e493700495fd80f6004b7f2b4fe004d9e345c5004fbc4701e0051d8b52540053f2cf169005609e3e5d00581d41b92005a2c36233005c360e7b0005e3a1833c006037a135300622df833a00641c6d08f006602510bd0067def767d0069b1b5740006b79e308f006d36dad5d006ee7fab3d00708ca3f890072243bc6d0073ae2b5d2007529e0630007696cd3360077f46925500794230d20007a7fa657f007bac519be007cc7c0865007dd1873e7007ec940617007fae8d37000808115e20008140898e20081ec9e99300828512b9a008309ab20a00837a349880083d6839f200841e747cd008451eb565008470d43bc00847b23328008470d43bc008451eb56500841e747cd0083d6839f200837a34988008309ab20a00828512b9a0081ec9e993008140898e200808115e20007fae8d370007ec940617007dd1873e7007cc7c0865007bac519be007a7fa657f00794230d200077f469255007696cd336007529e06300073ae2b5d20072243bc6d00708ca3f89006ee7fab3d006d36dad5d006b79e308f0069b1b57400067def767d006602510bd00641c6d08f00622df833a006037a1353005e3a1833c005c360e7b0005a2c3623300581d41b92005609e3e5d0053f2cf1690051d8b5254004fbc4701e004d9e345c5004b7f2b4fe00495fd80f6004740e4937004522f849c004306b7c690040ecc4780003ed5bc5bc003cc239b6e003ab2d2d020038a819ad50036a29bd2c0034a2e20680032a9701620030b6c49fe002ecb58df7002ce7a07dd002b0c0964e002938fb97000276ed909e0025adfd85d0023f6be8890022496b2c40020a64c12b001f0da3549001d7fac74a001bfc9c57a001a84a1400001917e2ce30017b68204d001660995150015163c98f0013d77949b0012a4566f600117cd4cd4001060eefb0000f5099864000e4bc317c000d52549c7000c6431720000b8137974000aa93fe000009dc1e2bf000919a1a0f00086194e8a0007b3be70300070fe0ab4000675ba5980005e506ce000055d7e3930004ded5f45000468c0cea0003faef5c500039510461000336d099f0002dfdc1ca00028fdd9b40002467f3cf0002036ad460001c64a30e00018ec76e500015c8d43d00012f47512000106a269f0000e24cded0000c1f6c390000a55232600008c138bd000075f1b2a000062a6433000051edc7000004387e20000037377b300002cc2df1000023f3dbd00001c97d6d0000167fdb300001180a1400000d728e100000a31ac00000079d9b3000005997a00000040bc70000002de3a7000001fd9a000000159860000000e4413000000927440000005aee70000003663f0000001f2c30000001101100000008c120000000435500000001dcc00000000be80000000042f0000000013e0000000004b0000000000d00000000001000000000000000000000000000000000
  | false, true, 1 => 0x4da34df66604db88a2d2804ddbd2032904e0cfb524c04e4bcc53aa04e97fcc85504ef1375e3704f571b417c04fc93dca3b050472c366a050d06d618705164836d4205202ed50f8052ab2848480535cb11ba705417054022054d9a3cd7e055a40e4b8605675c958aa0574e5d2cbf0582d55fb8505912443a95059fcbcce9805aec59238105be0b7333305cd9797de005dd646f6e605ed6cae8ba05fdab4d20d060e1b83dfa061eb8c98de062f7ed030306406982249065174ff38806629d99c650673dfd3e110685385c9560696a40d43f06a81fe717f06b9a9109c606cb3cd370406dcd89a1b806ee79ee02d07001e757af0711c3f1fa80723683e68f0735094d8940746a528800075839ed71c0769c5ce3a7077b470f3a8078cbc06398079e23195c807af7abe2f007c0c178bd107d1f5dabdb07e31682cc307f4221baf80805175bae90815f503f0a0826b9dfe90083764c4cd00847f49113a0858682bfe30868be852980878f69426608890f58195089907d761608a8df1f44908b89443a2508c8265eab108d794909cf08e6ddff84d08f601d70400904ff481950913d588ee4092283d4a770931096b384093f6591397094d978fc25095b9eb444a09697a506b2097729b9f960984ac4aaef099201602b8099f285bd5109ac20a2c0109b8e99d98a09c582b88da09d1eb633ce09de2310a0d09ea2936ff209f5fd4fd8a0a019ed7da10a0d0d4ece20a1848379010a234f17ff60a2e2178f410a38bee633e0a4326ee6820a4d59231420a5755188c60a611a65edf0a6aa8a51700a73ff729f50a7d1e6dd160a860538a410a8eb377b4b0a9728d24150a9f64f22390aa76783cbb0aaf30363bf0ab6bebb0460abe12c63ee0ac52c0e8b40acc0a4d0be0ad2ad3d6260ad9149dacc0adf402e8240ae52fb2f0f0aeae2f07b30af059af1560af593b923d0afa90db78a0aff50e55210b03d3a858e0b0818f89e60b0c20ac9b60b0fea9d2eb0b1376a59be0b16c4a38a30b19d4770360b1ca60272f0b1f392aa520b218dd6c630b23a3f061e0b257b636260b27141e1040b286e1111b0b29892f6a00b2a656e79b0b2b02c5fdb0b2b61300f70b2b80a924c0b2b61300f70b2b02c5fdb0b2a656e79b0b29892f6a00b286e1111b0b27141e1040b257b636260b23a3f061e0b218dd6c630b1f392aa520b1ca60272f0b19d4770360b16c4a38a30b1376a59be0b0fea9d2eb0b0c20ac9b60b0818f89e60b03d3a858e0aff50e55210afa90db78a0af593b923d0af059af1560aeae2f07b30ae52fb2f0f0adf402e8240ad9149dacc0ad2ad3d6260acc0a4d0be0ac52c0e8b40abe12c63ee0ab6bebb0460aaf30363bf0aa76783cbb0a9f64f22390a9728d24150a8eb377b4b0a860538a410a7d1e6dd160a73ff729f50a6aa8a51700a611a65edf0a5755188c60a4d59231420a4326ee6820a38bee633e0a2e2178f410a234f17ff60a1848379010a0d0d4ece20a019ed7da109f5fd4fd8a09ea2936ff209de2310a0d09d1eb633ce09c582b88da09b8e99d98a09ac20a2c01099f285bd51099201602b80984ac4aaef097729b9f9609697a506b2095b9eb444a094d978fc25093f65913970931096b384092283d4a770913d588ee40904ff4819508f601d704008e6ddff84d08d794909cf08c8265eab108b89443a2508a8df1f449089907d761608890f581950878f6942660868be852980858682bfe30847f49113a083764c4cd00826b9dfe900815f503f0a0805175bae907f4221baf807e31682cc307d1f5dabdb07c0c178bd107af7abe2f0079e23195c8078cbc06398077b470f3a80769c5ce3a7075839ed71c0746a5288000735094d8940723683e68f0711c3f1fa807001e757af06ee79ee02d06dcd89a1b806cb3cd370406b9a9109c606a81fe717f0696a40d43f0685385c9560673dfd3e1106629d99c65065174ff38806406982249062f7ed0303061eb8c98de060e1b83dfa05fdab4d20d05ed6cae8ba05dd646f6e605cd9797de005be0b7333305aec592381059fcbcce9805912443a950582d55fb850574e5d2cbf05675c958aa055a40e4b86054d9a3cd7e054170540220535cb11ba7052ab28484805202ed50f805164836d42050d06d6187050472c366a04fc93dca3b04f571b417c04ef1375e3704e97fcc85504e4bcc53aa04e0cfb524c04ddbd2032904db88a2d2804da34df66604d9c370555
  | false, true, 2 => 0x19e3772f16019f1a28e7601a0935b5e701a2a21283201a544f9f5b01a87a66fd201ac405ffb201b094a4cf601b574b7d2601badde712c01c0cd5587a01c74003f4301ce32d946001d5a2aa44901dd8c4077e01e5ec6036301eebfcdd4401f80351fdd0201b3bd401020bcdead6502164ec2cbd0221333b858022c785ac9e02381b36594024418f429902506eca56d025d19fed75026a17e7013027765e6ec802850170bbe0292e803d4702a1172c0af02af8c80cc502be45a445c02cd404290002dc7a10e0502ebf0ccc1602fba23b555030b8c28a20031bac66e89032c00ce078033c873ae90034d3d8efbd035e21afb7a036f31862c303806afe9ab0391cc0819403a3529440003b4fc96df003c6c805bcf03d8b2d85dc03eabb07d0b03fcde8e862040f1b682b304216f918c40433d9087cf044655cbc5d0458e3db170046b8136ff6047e2be0e860490e1db15f04a3a128a9d04b667cdaae04c933cf0f604dc0332ca604eed3ffdbd0501a43e636051471f7b5805273b3672b0539fe06a11054cb875c74055f689309a05720c6f48b0584a21d411059727b1ac905a99b4365005bbfaeb87805ce44c599105e076efabf05f28f8a86206048cb9c7e06166ca413906282d733580639cd544cd064b4a77f40065ca3126a8066dd55bbe4067edf8ff53068fbfef37506a074bdf8c06b0fc4523a06c154d242306d17cb7a8a06e1724c9f306f133ed8ba0700bffc1ab071014df69a071f31042ef072e12dce34073cb8e1e96074b2191b6807594b70f9a0767350ac290774dcf0a89078241baf06078f6208b1c079c3c7ffc607a8cfcdfc407b51aa71d407c11bc72e507ccd1f183d07d83bf119207e35898b1b07ee26c2f9007f8a552a230802d33286a080caf55c3a081638b7d78081f6e5cbd908284f5109c0830daaa02608390f85ba10840ed0b2840848726a408084f9edc098085671a2b2a085cea09a8808630765a900868c914d5d086e2e7ec640873371497e0877e250fe5087c2fb851808801ed89be0883af49a640886e0ad03d0889b2ae1c3088c250234c088e3768791088fe9aa01d08913b99daf08922d1508b0892be028b40892ee536190892be028b408922d1508b08913b99daf088fe9aa01d088e3768791088c250234c0889b2ae1c30886e0ad03d0883af49a6408801ed89be087c2fb85180877e250fe50873371497e086e2e7ec640868c914d5d08630765a90085cea09a88085671a2b2a084f9edc0980848726a4080840ed0b28408390f85ba10830daaa02608284f5109c081f6e5cbd9081638b7d78080caf55c3a0802d33286a07f8a552a2307ee26c2f9007e35898b1b07d83bf119207ccd1f183d07c11bc72e507b51aa71d407a8cfcdfc4079c3c7ffc6078f6208b1c078241baf060774dcf0a890767350ac2907594b70f9a074b2191b68073cb8e1e96072e12dce34071f31042ef071014df69a0700bffc1ab06f133ed8ba06e1724c9f306d17cb7a8a06c154d242306b0fc4523a06a074bdf8c068fbfef375067edf8ff53066dd55bbe4065ca3126a8064b4a77f400639cd544cd06282d7335806166ca413906048cb9c7e05f28f8a86205e076efabf05ce44c599105bbfaeb87805a99b43650059727b1ac90584a21d41105720c6f48b055f689309a054cb875c740539fe06a1105273b3672b051471f7b580501a43e63604eed3ffdbd04dc0332ca604c933cf0f604b667cdaae04a3a128a9d0490e1db15f047e2be0e86046b8136ff60458e3db170044655cbc5d0433d9087cf04216f918c4040f1b682b303fcde8e86203eabb07d0b03d8b2d85dc03c6c805bcf03b4fc96df003a352944000391cc0819403806afe9ab036f31862c3035e21afb7a034d3d8efbd033c873ae90032c00ce078031bac66e89030b8c28a2002fba23b55502ebf0ccc1602dc7a10e0502cd404290002be45a445c02af8c80cc502a1172c0af0292e803d4702850170bbe027765e6ec8026a17e7013025d19fed7502506eca56d024418f429902381b36594022c785ac9e0221333b85802164ec2cbd020bcdead650201b3bd40101f80351fdd01eebfcdd4401e5ec6036301dd8c4077e01d5a2aa44901ce32d946001c74003f4301c0cd5587a01badde712c01b574b7d2601b094a4cf601ac405ffb201a87a66fd201a544f9f5b01a2a21283201a0935b5e7019f1a28e76019e3772f16019debd01c7
  | false, true, 3 => 0x8a1f18838008a908d5c1008b4d964db008c561d279008daa03d40008f492540a0091335670100936867a470095e8259350098b25a939009bc6cfb68009f254dc2c00a2cd9e06700a6bf8afc600aafae0c1300af7f6d57500b44d00bc900b9636cd3c00bec28527200c46a1e88a00ca5a0e94900d0922b1dd00d7124986800ddda3e0bf00e4e9db08b00ec40f031800f3df49d0300fbc4affef0103f0e5e6e010c63a903101151cb06a7011e1bac20e0127604470b0130ea194d3013ab8c1be50144cbcb569014f22b9b1e0159bd05feb01649a1e90e016fb9667d9017b1a3540c0186bbd66c401929d895ed019ebe8104a01ab1de39f901b7baca98501c4944256401d1a94a20001def8d402d01ec81c4c0f01fa42f3c7302083b2b28d02166927a250224cb98a1d0233612055c02422853c1c02511fbad8a026045d09bf026f9903411027f17b45b8028ec0390b9029e90da32a02ae87d4ab702bea35987602cee18e50202df408d4cf02efbe65cd00300591c74e03110eab9060321dd0367b0332c20a98a0343bb9e72b0354c79356e0365e3b51a703770dc76ce0388438640a039982a636903aac8d50c603bc13ba0d303cd60f684d03deae2634e03eff8dfcc704013eb561604127d34ebd0423b1e8c2f0434da581bd0445f4078930456fc797ce0467f12eca60478cfa72a404899561be7049a3fdd97c04aacc9a3b204bb391828804cb82d960c04dba761ecf04eba43864d04fb76e675e050b1cf969b051a9402ac20529d9985130538eb5599d0547c6db788055669d114a0564d1e44ce0572fcca3840580e83fa69058e92099e8059bf7f5dae05a917db45f05b5ef9a73105c27d1e16105cebe5b79505dab152f0c05e654104b605f1a4ab42005fca147e3b06074816ff4061197568ab061b8d5207206252862e25062e66f0d4e063747723db063fc86c79b0647e874391064fa62dd050657004d867065df597df3066484e1e25066aad115e606706d1d2880675c40d580067ab0fb7df067f3312d9b068349908820686f3c3b04068a310daa8068d00e2253068f62c743906915655b9d0692db38e410693f12ed9c069498087c60694cfa9821069498087c60693f12ed9c0692db38e4106915655b9d068f62c7439068d00e2253068a310daa80686f3c3b0406834990882067f3312d9b067ab0fb7df0675c40d58006706d1d288066aad115e6066484e1e25065df597df30657004d867064fa62dd050647e874391063fc86c79b063747723db062e66f0d4e06252862e25061b8d52072061197568ab06074816ff405fca147e3b05f1a4ab42005e654104b605dab152f0c05cebe5b79505c27d1e16105b5ef9a73105a917db45f059bf7f5dae058e92099e80580e83fa690572fcca3840564d1e44ce055669d114a0547c6db7880538eb5599d0529d998513051a9402ac2050b1cf969b04fb76e675e04eba43864d04dba761ecf04cb82d960c04bb391828804aacc9a3b2049a3fdd97c04899561be70478cfa72a40467f12eca60456fc797ce0445f4078930434da581bd0423b1e8c2f04127d34ebd04013eb561603eff8dfcc703deae2634e03cd60f684d03bc13ba0d303aac8d50c6039982a63690388438640a03770dc76ce0365e3b51a70354c79356e0343bb9e72b0332c20a98a0321dd0367b03110eab9060300591c74e02efbe65cd002df408d4cf02cee18e50202bea35987602ae87d4ab7029e90da32a028ec0390b9027f17b45b8026f9903411026045d09bf02511fbad8a02422853c1c0233612055c0224cb98a1d02166927a2502083b2b28d01fa42f3c7301ec81c4c0f01def8d402d01d1a94a20001c4944256401b7baca98501ab1de39f9019ebe8104a01929d895ed0186bbd66c4017b1a3540c016fb9667d901649a1e90e0159bd05feb014f22b9b1e0144cbcb569013ab8c1be50130ea194d30127604470b011e1bac20e01151cb06a7010c63a90310103f0e5e6e00fbc4affef00f3df49d0300ec40f031800e4e9db08b00ddda3e0bf00d7124986800d0922b1dd00ca5a0e94900c46a1e88a00bec28527200b9636cd3c00b44d00bc900af7f6d57500aafae0c1300a6bf8afc600a2cd9e067009f254dc2c009bc6cfb680098b25a9390095e82593500936867a4700913356701008f492540a008daa03d40008c561d279008b4d964db008a908d5c1008a1f188380089f9455ed
  | false, true, 4 => 0x2e0e922d6002e410a814002e9540400002f0b5722d002fa38105d00305dfdbef00313b1ae7300323b3394a00335eb00410034a605328003611b46400037a24a9aa0039585ffbb003b3497257003d379c763003f62254670041b4ef17c004430beb9f0046d65f6910049a6a1e50004ca25b85a004fca654bc00531f9af0d0056a2d9f76005a5500bb3005e36ed84b0062497d9de00668d8c6af006b03f286b006fad84e2b00748b13ec200799d6ab53007ee54e2330084637c220008a18aadc600900587f9b00962ab7e10009c88d501a00a3206f21700a9f20ab0300b0fe2021b00b8451b4cb00bfc75ad0500c7852f7fd00cf7edbd3900d7b49361600e0267a5a600e8d4a510000f1bf177f000fae5c4e1d0104488f495010de7473cf0117c1ab6170121d768276012c28178070136b3409cc01417857af2014c76bdb950157adc060001631c99c67016ec270720017a9e5735d0186af4d2610192f43d942019f6c0011901ac15587c901b8eef713901c5f77891601d32d6651c01e08f367d401ee1b4c3e401fbcff7fd30209ab77a530217abf6f0b0225cf8fbd80234144a6970242781e35b0250f8f1b27025f949b31c026e48e141b027d137b2d7028bf21185d029ae23eb0602a9e18f7d202b8ed83c2a02c8038f00902d7211908102e6437eaa202f568126b503048c1d3cb0313acdf3a40322c7906db0331d96195b0340df7cf21034fd70712a035ebd1fab0036d8ee268e037c4967cdb038ae9c60ad03996d11e0303a7d05f7d003b610c362303c42b5346103d21d26f9203dfe3594bc03ed7b08f3f03fae15973204081373fbe04150e885670421cfcdc50042e5483e5a043a99f393704469d6fc4c04525c5667b045dd4113b904690216a700473e3ea8b6047e771f1380488b9557f50492a83eea6049c419d0df04a58342fe504ae6b15e2804b6f70da6904bf2535a8104c6f3ad5c404ce60a8f0504d56a71e2604dc0f6794304e24dffd6504e824c76c604ed926289604f2958d44b04f72d1c07004fb57fbef004ff15332e2050263e15cc0505433fc600507b2a1aad0509b1747c5050b3f400d6050c5ba6bb3050d06658d6050d3f544be050d06658d6050c5ba6bb3050b3f400d60509b1747c50507b2a1aad0505433fc60050263e15cc04ff15332e204fb57fbef004f72d1c07004f2958d44b04ed926289604e824c76c604e24dffd6504dc0f6794304d56a71e2604ce60a8f0504c6f3ad5c404bf2535a8104b6f70da6904ae6b15e2804a58342fe5049c419d0df0492a83eea60488b9557f5047e771f1380473e3ea8b604690216a70045dd4113b904525c5667b04469d6fc4c043a99f3937042e5483e5a0421cfcdc5004150e8856704081373fbe03fae15973203ed7b08f3f03dfe3594bc03d21d26f9203c42b5346103b610c362303a7d05f7d003996d11e03038ae9c60ad037c4967cdb036d8ee268e035ebd1fab0034fd70712a0340df7cf210331d96195b0322c7906db0313acdf3a403048c1d3cb02f568126b502e6437eaa202d7211908102c8038f00902b8ed83c2a02a9e18f7d2029ae23eb06028bf21185d027d137b2d7026e48e141b025f949b31c0250f8f1b270242781e35b0234144a6970225cf8fbd80217abf6f0b0209ab77a5301fbcff7fd301ee1b4c3e401e08f367d401d32d6651c01c5f77891601b8eef713901ac15587c9019f6c001190192f43d9420186af4d261017a9e5735d016ec27072001631c99c670157adc0600014c76bdb9501417857af20136b3409cc012c28178070121d7682760117c1ab617010de7473cf0104488f49500fae5c4e1d00f1bf177f000e8d4a510000e0267a5a600d7b49361600cf7edbd3900c7852f7fd00bfc75ad0500b8451b4cb00b0fe2021b00a9f20ab0300a3206f217009c88d501a00962ab7e1000900587f9b008a18aadc60084637c220007ee54e23300799d6ab5300748b13ec2006fad84e2b006b03f286b00668d8c6af0062497d9de005e36ed84b005a5500bb30056a2d9f7600531f9af0d004fca654bc004ca25b85a0049a6a1e500046d65f691004430beb9f0041b4ef17c003f6225467003d379c763003b34972570039585ffbb0037a24a9aa003611b46400034a60532800335eb004100323b3394a00313b1ae7300305dfdbef002fa38105d002f0b5722d002e9540400002e410a814002e0e922d6002dfdc1ca4
  | true, false, 1 => 0x124db9a42a01269ca08c801298649739012d94921410132c1faedb013907a437701405d6fe230148ba27c51015213a6602015c5f00ac9016790af95101739cb7e4a018076cfb61018e1280b11019c63469f101ab5caa1c201baf25758101cb183102601dbc25f9a201ece55d6c801fe75ff9a70210697c81b0222b56fe7502354fdd3bb02482f304cb025b4a3cb09026e983c2da028210cc58a0295abeb9c202a961f5d3a02bd2ba09d802d101f780802e4de57fc702f8ba6d984030c902dfc3032059d5234033411e1ab90347b3114be035b385d726036e9cf80e90381dc488830394f1e8e2e03a7d9a30ed03ba8f6e64103cd0f6d49403df55eb01f03f15f59a43040328503280414ad88d8d0425ebdf49e0436e04f3c0044787f30180457e0023cf0467e5d0add047796cd14f0486f0802e30495f08bbe604a494a9b4204b2daab59604c0c07895c04ce440f3f004db638277804e81cfa19804f46eb22e1050056fa6eb050bd435d130516e4da1d00521876f889052bba905f305357ce8ae4053ecd35f8b0547aa46f17055012fb3ba055806432fb055f831fa66056688a1c7c056d15eadef05732a2c3200578c4a6dd4057de4abb2d0582899b1ce0586b2e503a058a6008b5c058d9094d460590442740e05927a6d0e30594332273f05956e12c4605962b1864505966a1cc5c05962b1864505956e12c460594332273f05927a6d0e30590442740e058d9094d46058a6008b5c0586b2e503a0582899b1ce057de4abb2d0578c4a6dd405732a2c320056d15eadef056688a1c7c055f831fa66055806432fb055012fb3ba0547aa46f17053ecd35f8b05357ce8ae4052bba905f30521876f8890516e4da1d0050bd435d13050056fa6eb04f46eb22e104e81cfa19804db638277804ce440f3f004c0c07895c04b2daab59604a494a9b420495f08bbe60486f0802e3047796cd14f0467e5d0add0457e0023cf044787f30180436e04f3c00425ebdf49e0414ad88d8d0403285032803f15f59a4303df55eb01f03cd0f6d49403ba8f6e64103a7d9a30ed0394f1e8e2e0381dc48883036e9cf80e9035b385d7260347b3114be033411e1ab9032059d5234030c902dfc302f8ba6d98402e4de57fc702d101f780802bd2ba09d802a961f5d3a0295abeb9c2028210cc58a026e983c2da025b4a3cb0902482f304cb02354fdd3bb0222b56fe750210697c81b01fe75ff9a701ece55d6c801dbc25f9a201cb183102601baf25758101ab5caa1c2019c63469f1018e1280b11018076cfb6101739cb7e4a016790af951015c5f00ac9015213a66020148ba27c5101405d6fe23013907a43770132c1faedb012d94921410129864973901269ca08c80124db9a42a012445a78ec
  | true, false, 2 => 0x1705c639b00174c959e90017c31b7ca00186a15cf400194286205001a4da99d3001b8cef996001d01eeecb001eae5aa14002093f66110022b48b08d002511dbb780027ad9ba14002a8964d74002da6b0278003106ce2490034aae1589003893d99c1003cc2707f500413726b190045f2424ba004af3cde3f00503b9850f0055c934ff4005b9bfcc4e0061b30f1a600680d53a69006ea97c0cc00758605ed2007ca13d0cb0083f93d984008b8bf67bf0093572bc68009b587913900a38d53f8300abf30e6e200b486d93a900bd45c64f700c62ccb24500cf38c306d00d8667161100e1b283f6b00eb199516300f4982dc0b00fe2ac7c680107cdcfd9001117da7922011b36a770e0124f520cc5012eb55fbb6013873acf3001422c4f9a7014bdb8f15501557db4c3e015f0f0db9c01688bec6aa0171f0aa4d5017b39a975101846356213018d6a2842f01964aa4f8d019f016000f01a78afd20801afe43181701b809c505901bff8938f601c7ad8e40201cf25bcab601d65e3dff601dd544a22301e40532c4701ea6e6467701f08d6758a01f65fe0a1301fbe392e930201165f4f50205f646342020a8167f8e020eb605b2002129281ccd02161560a8b02193d49232021c090516a021e7781cd2022087d064b0222392626f02238adcd3802247c72dca02250d8b96a02253def59d02250d8b96a02247c72dca02238adcd380222392626f022087d064b021e7781cd2021c090516a02193d4923202161560a8b02129281ccd020eb605b20020a8167f8e0205f6463420201165f4f501fbe392e9301f65fe0a1301f08d6758a01ea6e6467701e40532c4701dd544a22301d65e3dff601cf25bcab601c7ad8e40201bff8938f601b809c505901afe43181701a78afd208019f016000f01964aa4f8d018d6a2842f01846356213017b39a97510171f0aa4d501688bec6aa015f0f0db9c01557db4c3e014bdb8f15501422c4f9a7013873acf30012eb55fbb60124f520cc5011b36a770e01117da79220107cdcfd9000fe2ac7c6800f4982dc0b00eb199516300e1b283f6b00d8667161100cf38c306d00c62ccb24500bd45c64f700b486d93a900abf30e6e200a38d53f83009b58791390093572bc68008b8bf67bf0083f93d984007ca13d0cb00758605ed2006ea97c0cc00680d53a690061b30f1a6005b9bfcc4e0055c934ff400503b9850f004af3cde3f0045f2424ba00413726b19003cc2707f5003893d99c10034aae1589003106ce249002da6b0278002a8964d740027ad9ba14002511dbb780022b48b08d002093f6611001eae5aa14001d01eeecb001b8cef996001a4da99d30019428620500186a15cf40017c31b7ca00174c959e9001705c639b0016ee38d73
  | true, false, 3 => 0x1cf546c10001d7b46a20001e5d59530001f9f98a90002147bd19000235d17b400025e889a100028f478780002c8cbf2f00030be9b300003598956d0003b2a675b0004184dc0500048b9ad6c00050db5ea000059fd130d000643263950006f8f32090007c277b9d0008a0f2af20009959ea41000aa1af62c000bc64f1a8000d049bb67000e5da4512000fd266ca3001163cd817001312ad3a10014dfc32870016cbb32bc0018d70634f001b0228db3001d4d6a1ea001fb8fa587002244ea5940024f12ab3d0027bd8b347002aa9ba83f002db545f4b0030df99795003427ffc3600378da2897003b0f8af21003eaca2239004263b1f6500463365c8b004a1a4b727004e16d45680052275691a00564a0e441005a7d1ef43005ebe9509900630c675d900676478e06006bc49a50b00702a8c03f007493ffbda0078fe9a940007d67f6e010081cda636b00862d336a8008a8424927008ecffd15b00930e3fb9000973c70ad4009b58179c4009f5ec1b3000a34e03a6c00a7237bb4600aadcd397000ae77c275400b1f20ec3400b5499017900b87c30f1e00bb87f072600be6ae3fed00c12338d6700c3af3591200c60d3b89e00c83bc833700ca397655200cc04ff30400cd9d3b8ba00cf0124a6000d02fd50d100d1288959900d1eaa0cf500d2759de0e00d2c92696700d2e504d7600d2c92696700d2759de0e00d1eaa0cf500d1288959900d02fd50d100cf0124a6000cd9d3b8ba00cc04ff30400ca397655200c83bc833700c60d3b89e00c3af3591200c12338d6700be6ae3fed00bb87f072600b87c30f1e00b5499017900b1f20ec3400ae77c275400aadcd397000a7237bb4600a34e03a6c009f5ec1b30009b58179c400973c70ad400930e3fb90008ecffd15b008a842492700862d336a80081cda636b007d67f6e010078fe9a940007493ffbda00702a8c03f006bc49a50b00676478e0600630c675d9005ebe95099005a7d1ef4300564a0e4410052275691a004e16d4568004a1a4b72700463365c8b004263b1f65003eaca2239003b0f8af2100378da2897003427ffc360030df99795002db545f4b002aa9ba83f0027bd8b3470024f12ab3d002244ea594001fb8fa587001d4d6a1ea001b0228db30018d70634f0016cbb32bc0014dfc3287001312ad3a1001163cd817000fd266ca3000e5da4512000d049bb67000bc64f1a8000aa1af62c0009959ea410008a0f2af20007c277b9d0006f8f32090006432639500059fd130d00050db5ea000048b9ad6c0004184dc050003b2a675b0003598956d00030be9b300002c8cbf2f00028f4787800025e889a1000235d17b40002147bd190001f9f98a90001e5d59530001d7b46a20001cf546c10001cc8e25b
  | true, false, 4 => 0x246c8750000254dee8000026cd3cf000028f60bc00002bd8e0f00002f8b75100003429072000039d2bc3000040b004d000048ef056000052c4fb300005e6e9a100006c305d600007c56c7f00008f368f50000a52cae60000be9e5c60000dbf8e730000fdb16e8000124447f4000150359040001820e5fb0001ba5e32a0001f9b8f98000240b659900028ff09fd0002e8039ec0003498b7a60003b52365900042b6453b0004ace3a2200053a31bcb0005d3d8bfe00067a5b1d100072e3242a0007efcd4bc0008bf8fbaa00099dd03f9000a8ad7900000b86df4f9000c92110d6000dac85580000ed642e9d00100f3def3001157576840012ae5ca7e00141406efc001587fb2c1001709c9ce1001898eec6b001a34d1a12001bdcc5bdc001d900aaca001f4dcca7e002115252d20022e51bb490024bca685f00269aaba9700287e01f38002a657229a002c4fb83fd002e3b84ab40030277dc9c003212415b30033fa660b10035de7d0840037bd13a84003994b513b003b63ebfa6003d29444b6003ee34cef70040909983600422fc40f50043bf6eb9100453e456ec0046aaff8780048046157e0049493db83004a7877796004b9102c81004c91e67a5004d7a3d476004e4936e6a004efe19153004f98408010050172192000507a492310050c15d0a40050ec1c8f40050fa60bc50050ec1c8f40050c15d0a400507a4923100501721920004f9840801004efe19153004e4936e6a004d7a3d476004c91e67a5004b9102c81004a78777960049493db830048046157e0046aaff87800453e456ec0043bf6eb9100422fc40f500409099836003ee34cef7003d29444b6003b63ebfa6003994b513b0037bd13a840035de7d0840033fa660b1003212415b30030277dc9c002e3b84ab4002c4fb83fd002a657229a00287e01f3800269aaba970024bca685f0022e51bb49002115252d2001f4dcca7e001d900aaca001bdcc5bdc001a34d1a12001898eec6b001709c9ce1001587fb2c100141406efc0012ae5ca7e0011575768400100f3def3000ed642e9d000dac85580000c92110d6000b86df4f9000a8ad790000099dd03f90008bf8fbaa0007efcd4bc00072e3242a00067a5b1d10005d3d8bfe00053a31bcb0004ace3a2200042b6453b0003b5236590003498b7a60002e8039ec00028ff09fd000240b65990001f9b8f980001ba5e32a0001820e5fb00015035904000124447f40000fdb16e80000dbf8e730000be9e5c60000a52cae600008f368f500007c56c7f00006c305d600005e6e9a1000052c4fb3000048ef056000040b004d000039d2bc30000342907200002f8b75100002bd8e0f000028f60bc000026cd3cf0000254dee80000246c87500002422274
  | true, true, 1 => 0x54d39fa8bd054efb00d5a0551e4a9bcc0555f2f25d4055b205b36d056166048090568bbd02b5057118880e4057a7206a950584bd60f5b058fef0fde4059bfb182dd05a8d52fff405b670e0fa405c4c1a6e8305d3bb0a65505e350b7a1305f376914b8060420bfe34061543bdb5b0626d45fe390638c7dccae064b13d0308065dae3d84e06708d9095d0683a89cf9b0696f69c76d06aa6f2ca1d06be0a4be5406d1c0561cc06e58a00e6a06f96057c9b070d3cb8459072118cde160734ee8e4550748b8356c6075c7041f4b07701171950078396bdbb80796fb5857b07aa3aa8d1507bd50492c107d0380357f07e2edcead307f56dcd9260807b44b4b20819bdb9ed6082b86b07bb083d0be921f084e4a3f931085f3eaf852086fe6534aa08803e6286108904430f6f089ff52d5e108af4ee077508be4eec07808ccf309fd408db390ba2808e91ed8def08f6a26f8820903c1e2c0a09107b5a62b091ccd127730928b55ab7d093432961a6093f433a6620949e5cfd1b095418f0a86095ddb48f7609672b9641d097008a73a90978715b84c098064a378d0987e17fef8098ee70210e0995744b282099b888c7b209a1230726609a6430bfbf09aae7fb66009af11454cc09b2be68fef09b5eef51d809b8a2878a009bad8cd57509bc9182bd109bdcc730d809be8978ad809bec87d0ee09be8978ad809bdcc730d809bc9182bd109bad8cd57509b8a2878a009b5eef51d809b2be68fef09af11454cc09aae7fb66009a6430bfbf09a12307266099b888c7b20995744b282098ee70210e0987e17fef8098064a378d0978715b84c097008a73a909672b9641d095ddb48f76095418f0a860949e5cfd1b093f433a662093432961a60928b55ab7d091ccd1277309107b5a62b0903c1e2c0a08f6a26f88208e91ed8def08db390ba2808ccf309fd408be4eec07808af4ee0775089ff52d5e108904430f6f08803e62861086fe6534aa085f3eaf852084e4a3f931083d0be921f082b86b07bb0819bdb9ed60807b44b4b207f56dcd92607e2edcead307d0380357f07bd50492c107aa3aa8d150796fb5857b078396bdbb807701171950075c7041f4b0748b8356c60734ee8e455072118cde16070d3cb845906f96057c9b06e58a00e6a06d1c0561cc06be0a4be5406aa6f2ca1d0696f69c76d0683a89cf9b06708d9095d065dae3d84e064b13d03080638c7dccae0626d45fe39061543bdb5b060420bfe3405f376914b805e350b7a1305d3bb0a65505c4c1a6e8305b670e0fa405a8d52fff4059bfb182dd058fef0fde40584bd60f5b057a7206a95057118880e40568bbd02b505616604809055b205b36d0555f2f25d40551e4a9bcc054efb00d5a054d39fa8bd054ca407d7e
  | true, true, 2 => 0x1ee79a799401efc10cdf301f1e1aa1cb01f4d9f281f01f8a7c34f501fd486c1af0202b8b8c1d0208f4fc96d020ff91e5ad0217c0a48f7022046c1bc0022986604f102337a2dd51023e1ca551602496818975025556b892b0261e29c7b4026f05c7fb7027cba305a0028af9c0bb50299be5d94302a901e767902b8be3cea002c8ed3ca3f02d988c62a302ea8abb01e02fbecff434030da97a0b2031fba15c90033218c075f0344bf6bbe00357a80d237036acc9e228037e271c5ae0391b189c1c03a565ece0503b93e511f303cd34c722003e1436531703f56447b6504099191c3d041dc56db1d0431fa0dc5d044629acea3045a4e8f72f046e6303ef10482616404d0496441559804aa058a81b04bda043fa804d10ed12a304e44bd167104f751f503e050a1bfe60b051ca4c2ff3052ee72c99f0540de3a3cb055285015e90563d6aefb80574ce88ad6058567edc4005959e585a205a56d5e68905b4d0b2d5405c3c4267e405d243a940605e04b4af7e05edd73c7c105fae3d093d06076d7ce3d061370dad52061eeaa87400629d7c9467063435471a8063e0052cae06473644faf064fd49ec870657d90a738065f415bfc206660b91b59066c35d4ce20671be79cc60676a401011067ae516edb067e80949ea0681757ffad0683c30c06106856899189068665b50970686ba1b4d6068665b5097068568991890683c30c0610681757ffad067e80949ea067ae516edb0676a4010110671be79cc6066c35d4ce206660b91b59065f415bfc20657d90a738064fd49ec8706473644faf063e0052cae063435471a80629d7c9467061eeaa8740061370dad5206076d7ce3d05fae3d093d05edd73c7c105e04b4af7e05d243a940605c3c4267e405b4d0b2d5405a56d5e68905959e585a2058567edc400574ce88ad60563d6aefb8055285015e90540de3a3cb052ee72c99f051ca4c2ff3050a1bfe60b04f751f503e04e44bd167104d10ed12a304bda043fa804aa058a81b049644155980482616404d046e6303ef1045a4e8f72f044629acea30431fa0dc5d041dc56db1d04099191c3d03f56447b6503e1436531703cd34c722003b93e511f303a565ece050391b189c1c037e271c5ae036acc9e2280357a80d2370344bf6bbe0033218c075f031fba15c90030da97a0b202fbecff43402ea8abb01e02d988c62a302c8ed3ca3f02b8be3cea002a901e76790299be5d943028af9c0bb5027cba305a0026f05c7fb70261e29c7b4025556b892b02496818975023e1ca551602337a2dd51022986604f1022046c1bc00217c0a48f7020ff91e5ad0208f4fc96d0202b8b8c1d01fd486c1af01f8a7c34f501f4d9f281f01f1e1aa1cb01efc10cdf301ee79a799401ee0c6af49
  | true, true, 3 => 0xb426a95b000b4d9b234900b60406fdc00b7a590afa00b9be2edf000bc4db783400bf53f69ed00c2d0adc2100c6c39361300cb2c51f7c00d00a86f6900d55dc17ab00db2580d0b00e16132c5d00e81031d0500ef31c313d00f6c5144d300fec939ace01073d2bab801101fc4e0101196fbfe1a01232bb53c3012d52197f20137e13b6c60142d7424c2014e322c6ad0159efcdc3501660dced8d017289abc1e017f60b3660018c9006ee7019a14996ae01a7eb2fa9401b6106040e01c48093cfc01d3380569f01e232c338a01f16caf4920200e18089702108cc3f12022069ddd570230740b6630240a6645290250fbdc93902616f465a50271fb5420b02829a9ad9f0293479441c02a3fca147a02b4b40c94402c5680d27802d612c90c702e6ae5821702f734c6f250307a019a240317ea4ee3903280d62faf03380352cc60347c61eee903574fcec4803669a739910375a02bbbb03845b259bd0392c5a2e0603a0d9fb7a503ae92a0ae603bbea2016603c8db2695503d560833ed03e1752a2e203ed14374ba03f838f0fef0402decacbb040d0167d6e04169c9d541041fac74d7c04282d2e8e104301b4354104377366b23043e3288b6b044455d7aee0449dac1bdb044ebef64ee0453006766104569d4ac7a0459941afc9045be3982ed045d8ac8de8045e88fa6f9045eddc18f0045e88fa6f9045d8ac8de8045be3982ed0459941afc904569d4ac7a04530067661044ebef64ee0449dac1bdb044455d7aee043e3288b6b04377366b2304301b4354104282d2e8e1041fac74d7c04169c9d541040d0167d6e0402decacbb03f838f0fef03ed14374ba03e1752a2e203d560833ed03c8db2695503bbea2016603ae92a0ae603a0d9fb7a50392c5a2e0603845b259bd0375a02bbbb03669a7399103574fcec480347c61eee903380352cc603280d62faf0317ea4ee390307a019a2402f734c6f2502e6ae5821702d612c90c702c5680d27802b4b40c94402a3fca147a0293479441c02829a9ad9f0271fb5420b02616f465a50250fbdc9390240a6645290230740b663022069ddd5702108cc3f120200e18089701f16caf49201e232c338a01d3380569f01c48093cfc01b6106040e01a7eb2fa94019a14996ae018c9006ee7017f60b3660017289abc1e01660dced8d0159efcdc35014e322c6ad0142d7424c20137e13b6c6012d52197f201232bb53c301196fbfe1a01101fc4e0101073d2bab800fec939ace00f6c5144d300ef31c313d00e81031d0500e16132c5d00db2580d0b00d55dc17ab00d00a86f6900cb2c51f7c00c6c39361300c2d0adc2100bf53f69ed00bc4db783400b9be2edf000b7a590afa00b60406fdc00b4d9b234900b426a95b000b3eafa361
  | true, true, 4 => 0x41a24e6970041f9550a700428a987420043566c7c700445d4518300459fb4f7000471e6bc120048da33fcf004ad3f0a32004d0c9a686004f853cc5300523ef2c3800553ae39c500587a3f2c6005bfe3a498005fc80b00d0063d8e4c5c006831f498c006cd45d2e10071c1331970076f97905c007c7e1bfe200824fefcc500886fab72e008edde5c5400959b12235009ca77d5b300a4034ab4500abae7127e00b3a8b8c8300bbf1b85a700c488d325700cd6d36f6500d69dda5f300e0197b2f800e9de9d29a00f3eb88f5f00fe3e4b5530108d4b49310113ac583a2011ec28d090012a146d2a701359ed6af201415e6c49f014d4f964ed01596e83f1f0165b72cc8e017225528a3017eb4830c6018b601a81101982345eb201a4f905ce801b1dc3115f01bec7782da01cbb5684f001d8a06efb801e582dda2601f256ed6f701ff16c33da020bbc73ab4021842074b60224a17eeff0230d4d809f023cd61119b02489f2e2cb02542a3d633025f715b7a0026a6eb854002751c9b7e7027f7568ac3028973a422d029311f715e029c4b33eb702a51a5a65d02ad7a9bae602b5675e3d402bcdc419a202c3d521f2702ca4e1b80c02d0438dc2a02d5b21e79902da96bc73202deeea216e02e2b757b6202e5eeb59c102e892e5dbb02eaa265d9f02ec1c0792102ecfef293c02ed4aa4b9202ecfef293c02ec1c0792102eaa265d9f02e892e5dbb02e5eeb59c102e2b757b6202deeea216e02da96bc73202d5b21e79902d0438dc2a02ca4e1b80c02c3d521f2702bcdc419a202b5675e3d402ad7a9bae602a51a5a65d029c4b33eb7029311f715e028973a422d027f7568ac302751c9b7e7026a6eb8540025f715b7a002542a3d63302489f2e2cb023cd61119b0230d4d809f0224a17eeff021842074b6020bbc73ab401ff16c33da01f256ed6f701e582dda2601d8a06efb801cbb5684f001bec7782da01b1dc3115f01a4f905ce801982345eb2018b601a811017eb4830c6017225528a30165b72cc8e01596e83f1f014d4f964ed01415e6c49f01359ed6af2012a146d2a7011ec28d0900113ac583a20108d4b493100fe3e4b55300f3eb88f5f00e9de9d29a00e0197b2f800d69dda5f300cd6d36f6500c488d325700bbf1b85a700b3a8b8c8300abae7127e00a4034ab45009ca77d5b300959b12235008edde5c5400886fab72e00824fefcc5007c7e1bfe20076f97905c0071c133197006cd45d2e1006831f498c0063d8e4c5c005fc80b00d005bfe3a49800587a3f2c600553ae39c500523ef2c38004f853cc53004d0c9a686004ad3f0a320048da33fcf00471e6bc1200459fb4f7000445d451830043566c7c700428a987420041f9550a70041a24e69700418551dbf

  | _, _, _ => 0
def F (five s : Bool) (h i : Nat) : Nat :=
  if i=0 then 1000000000000 else (packed five s i >>> (44*h)) % 17592186044416
end Sphere4SmallTable
end

-- Sphere4Small16
section
namespace Sphere4Small16

open Sphere4Angles

abbrev Q : ℤ := Sphere4D7Error.Q
abbrev W := Fin 16 → ℤ
def n (five : Bool) : ℤ := if five then 20 else 14
def c (five : Bool) : ℤ := if five then 35 else 3
def D (five : Bool) : ℝ := if five then 5 else 4
def N (five : Bool) : ℝ := if five then 22 else 16
def P : Fin 14 → ℕ×ℕ :=
  ![(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,2),(3,0),(3,1),(4,0)]

def ix (i : Fin 14) : Fin 16 := ⟨i.val,by omega⟩
abbrev bit := Sphere4D7Error.bit

def mom (five : Bool) (Z : ℕ → ℤ) (i j : ℕ) : ℤ :=
  if (i,j) = (0,2) ∨ (i,j) = (2,0) then (if five then 154 else 12)*Q
  else if (i,j) = (1,1) then (if five then 154 else 12)*Z 1
  else if (i,j) = (0,4) ∨ (i,j) = (4,0) then (if five then 66 else 6)*Q
  else if (i,j) = (1,3) ∨ (i,j) = (3,1) then (if five then 66 else 6)*Z 1
  else if (i,j) = (2,2) then (if five then 22 else 2)*(Q+2*Z 2)
  else 0

def target (five : Bool) (Z : ℕ → ℤ) (i j : ℕ) : ℤ :=
  mom five Z i j - c five*(Z i+Z j)

def score (five : Bool) (w : W) (U V Z : ℕ → ℤ) (a b σ : Bool)
    (degA degB ε K : ℤ) (L : W) : ℤ :=
  (∑ k : Fin 14, w (ix k)*2^((P k).1+(P k).2)*2*
       (n five*c five*U (P k).1*V (P k).2-Q*target five Z (P k).1 (P k).2)) +
  c five*Q^2*
    (w 14*(n five*(bit a+bit b)-(degA+degB-2*bit σ)) +
       2*w 15*(n five*(bit a-bit b)-(degA-degB))) +
  2*c five*ε*Q^2*(n five*bit a*bit b-K) -
  2*c five*n five*Q*(∑ k : Fin 16, |w k| * L k)

noncomputable def feature (five : Bool) (X Y Z : ℝ) (k : Fin 14) : ℝ :=
  let i := (P k).1
  let j := (P k).2
  (2:ℝ)^(i+j)*(X^i*Y^j-
    (moment (N five) (D five) Z i j-Z^i-Z^j)/(n five : ℝ))

noncomputable def exactPart (five : Bool) (w : W) (a b σ : Bool) (degA degB ε K : ℤ) : ℝ :=
  let n' := (n five : ℝ)
  let ar := (bit a : ℝ)
  let br := (bit b : ℝ)
  let sr := (bit σ : ℝ)
  (w 14 : ℝ)*((ar+br)/2-((degA : ℝ)+degB-2*sr)/(2*n')) +
    (w 15 : ℝ)*(ar-br-((degA : ℝ)-degB)/n') + (ε : ℝ)*(ar*br-(K : ℝ)/n')

noncomputable def dual (five : Bool) (w : W) (X Y Z : ℝ) (a b σ : Bool)
    (degA degB ε K : ℤ) : ℝ :=
  (∑ k : Fin 14, (w (ix k) : ℝ)*feature five X Y Z k) + exactPart five w a b σ degA degB ε K

noncomputable def margin (w L : W) : ℝ :=
  (∑ k : Fin 16, |(w k : ℝ)| * (L k : ℝ)/(Q : ℝ)) -
  (∑ k : Fin 14, |(w (ix k) : ℝ)| * 1000/(Q : ℝ))

private theorem qpos : 0 < (Q : ℝ) := by norm_num [Sphere4D7Error.Q]
private theorem npos (five : Bool) : 0 < (n five : ℝ) := by cases five <;> norm_num [n]
private theorem cpos (five : Bool) : 0 < (c five : ℝ) := by cases five <;> norm_num [c]

private theorem bounds (k : Fin 14) : (P k).1 ≤ 4 ∧ (P k).2 ≤ 4 ∧ (P k).1+(P k).2 ≤ 4 := by
  fin_cases k <;> decide

private noncomputable def approx (five : Bool) (U V Z : ℕ → ℤ) (k : Fin 14) : ℝ :=
  let i := (P k).1
  let j := (P k).2
  (2:ℝ)^(i+j)*((U i : ℝ)/(Q : ℝ)*((V j : ℝ)/(Q : ℝ)) -
    (target five Z i j : ℝ)/((n five : ℝ)*(c five : ℝ)*(Q : ℝ)))

private theorem pclose {A : ℕ → ℤ} {x : ℝ}
    (h : ∀ i ≤ 4, |(A i : ℝ)-(Q : ℝ)*x^i| ≤ 2) {i : ℕ} (hi : i ≤ 4) :
    |(A i : ℝ)/(Q : ℝ)-x^i| ≤ 2/(Q : ℝ) := by
  rw [div_sub' qpos.ne', abs_div, abs_of_pos qpos]
  exact div_le_div_of_nonneg_right (h i hi) qpos.le

private theorem product_error {u v x y : ℝ} (hb : |u| ≤ 2) (hy : |y| ≤ 1)
    (hU : |u-x| ≤ 2/(Q : ℝ)) (hV : |v-y| ≤ 2/(Q : ℝ)) :
     |u*v-x*y| ≤ 6/(Q : ℝ) := by
  rw [show u*v-x*y = (u-x)*y+u*(v-y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hp := mul_le_mul hU hy (abs_nonneg _) (div_nonneg (by norm_num) qpos.le)
  have hq := mul_le_mul hb hV (abs_nonneg _) (by norm_num)
  norm_num [Sphere4D7Error.Q] at hp hq ⊢
  linarith only [hp,hq]

set_option maxHeartbeats 2000000 in
private theorem target_error (five : Bool) (Z : ℕ → ℤ) (T : ℝ)
    (hZ : ∀ i ≤ 4, |(Z i : ℝ)-(Q : ℝ)*T^i| ≤ 2) (k : Fin 14) :
    |(target five Z (P k).1 (P k).2 : ℝ)/((n five : ℝ)*(c five : ℝ)*(Q : ℝ)) -
        (moment (N five) (D five) T (P k).1 (P k).2 - T^(P k).1 - T^(P k).2)/(n five : ℝ)|
      ≤ 10/(Q : ℝ) := by
  have h0 := pclose hZ (show (0:ℕ) ≤ 4 by decide)
  have h1 := pclose hZ (show (1:ℕ) ≤ 4 by decide)
  have h2 := pclose hZ (show (2:ℕ) ≤ 4 by decide)
  have h3 := pclose hZ (show (3:ℕ) ≤ 4 by decide)
  have h4 := pclose hZ (show (4:ℕ) ≤ 4 by decide)
  have ⟨l0,u0⟩ := abs_le.mp h0
  have ⟨l1,u1⟩ := abs_le.mp h1
  have ⟨l2,u2⟩ := abs_le.mp h2
  have ⟨l3,u3⟩ := abs_le.mp h3
  have ⟨l4,u4⟩ := abs_le.mp h4
  refine abs_le.mpr ⟨?_,?_⟩ <;> cases five <;> fin_cases k <;>
    norm_num [P,target,mom,N,D,n,c,Sphere4D7Error.Q,moment] at l0 u0 l1 u1 l2 u2 l3 u3 l4 u4 ⊢ <;>
    nlinarith only [l0,u0,l1,u1,l2,u2,l3,u3,l4,u4]

private theorem approx_error (five : Bool) (U V Z : ℕ → ℤ) (X Y T : ℝ)
    (hU : ∀ i ≤ 4, |(U i : ℝ)-(Q : ℝ)*X^i| ≤ 2)
    (hV : ∀ i ≤ 4, |(V i : ℝ)-(Q : ℝ)*Y^i| ≤ 2)
    (hZ : ∀ i ≤ 4, |(Z i : ℝ)-(Q : ℝ)*T^i| ≤ 2)
    (hb : ∀ i ≤ 4, |(U i : ℝ)/(Q : ℝ)| ≤ 2)
    (hY : |Y| ≤ 1) (k : Fin 14) :
    |approx five U V Z k - feature five X Y T k| ≤ 1000/(Q : ℝ) := by
  have hk := bounds k
  have hh : |Y^(P k).2| ≤ 1 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg Y) hY _).trans (by simp)
  have hu := product_error (hb _ hk.1) hh (pclose hU hk.1) (pclose hV hk.2.1)
  have ht := target_error five Z T hZ k
  have hp : (2:ℝ)^((P k).1+(P k).2) ≤ 16 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk.2.2).trans (by norm_num)
  let w : ℝ := (2:ℝ)^((P k).1+(P k).2)
  let A : ℝ := (U (P k).1 : ℝ)/(Q : ℝ)*((V (P k).2 : ℝ)/(Q : ℝ))-X^(P k).1*Y^(P k).2
  let B : ℝ := (target five Z (P k).1 (P k).2 : ℝ)/((n five : ℝ)*(c five : ℝ)*(Q : ℝ)) -
     (moment (N five) (D five) T (P k).1 (P k).2 - T^(P k).1 - T^(P k).2)/(n five : ℝ)
  have e : approx five U V Z k - feature five X Y T k = w*(A-B) := by
    simp only [approx,feature,A,B,w]
    ring
  rw [e,abs_mul,abs_of_nonneg (show 0 ≤ w by dsimp [w]; positivity)]
  have ha : |A-B| ≤ 16/(Q : ℝ) := by
    have hu' : |A| ≤ 6/(Q : ℝ) := hu
    have ht' : |B| ≤ 10/(Q : ℝ) := ht
    rw [sub_eq_add_neg]
    refine (abs_add_le A (-B)).trans ?_
    rw [abs_neg]
    norm_num [Sphere4D7Error.Q] at hu' ht' ⊢
    linarith only [hu',ht']
  calc
    _ ≤ 16*(16/(Q : ℝ)) := mul_le_mul hp ha (abs_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num [Sphere4D7Error.Q]

private theorem score_cast (five : Bool) (w : W) (U V Z : ℕ → ℤ) (a b σ : Bool)
    (degA degB ε K : ℤ) (L : W) :
    (score five w U V Z a b σ degA degB ε K L : ℝ) =
    2*(c five : ℝ)*(n five : ℝ)*(Q : ℝ)^2 *
       ((∑ k : Fin 14, (w (ix k) : ℝ)*approx five U V Z k) +
        exactPart five w a b σ degA degB ε K -
        (∑ k : Fin 16, |(w k : ℝ)| * (L k : ℝ)/(Q : ℝ))) := by
  let k₀ : ℝ := 2*(c five : ℝ)*(n five : ℝ)*(Q : ℝ)^2
  simp only [score, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Int.cast_sum, Int.cast_abs]
  have h (k : Fin 14) :
      (w (ix k) : ℝ)*2^((P k).1+(P k).2)*2*
       ((n five : ℝ)*(c five : ℝ)*(U (P k).1 : ℝ)*(V (P k).2 : ℝ) -
        (Q : ℝ)*(target five Z (P k).1 (P k).2 : ℝ)) =
        k₀*((w (ix k) : ℝ)*approx five U V Z k) := by
    unfold approx k₀
    field_simp [qpos.ne',(npos five).ne',(cpos five).ne']
  have h' (k : Fin 16) :
      2*(c five : ℝ)*(n five : ℝ)*(Q : ℝ)*(|(w k : ℝ)| * (L k : ℝ)) =
        k₀*(|(w k : ℝ)| * (L k : ℝ)/(Q : ℝ)) := by
    unfold k₀
    field_simp [qpos.ne']
  change _ = k₀ * _
  conv_rhs => rw [mul_sub,mul_add]
  simp only [Finset.mul_sum,h,h']
  unfold exactPart k₀
  field_simp [(npos five).ne']
  ring

theorem score_sound (five : Bool) (w : W) (U V Z : ℕ → ℤ) (X Y T : ℝ) (a b σ : Bool)
    (degA degB ε K : ℤ) (L : W)
    (hU : ∀ i ≤ 4, |(U i : ℝ)-(Q : ℝ)*X^i| ≤ 2)
    (hV : ∀ i ≤ 4, |(V i : ℝ)-(Q : ℝ)*Y^i| ≤ 2)
    (hZ : ∀ i ≤ 4, |(Z i : ℝ)-(Q : ℝ)*T^i| ≤ 2)
    (hb : ∀ i ≤ 4, |(U i : ℝ)/(Q : ℝ)| ≤ 2)
    (hY : |Y| ≤ 1) (hs : 0 < score five w U V Z a b σ degA degB ε K L) :
    margin w L < dual five w X Y T a b σ degA degB ε K := by
  have h := (show (0:ℝ) < (score five w U V Z a b σ degA degB ε K L : ℝ) by exact_mod_cast hs)
  rw [score_cast] at h
  have ho := (mul_pos_iff_of_pos_left
    (mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (cpos five)) (npos five)) (pow_pos qpos 2))).mp h
  have he (k : Fin 14) :
      (w (ix k) : ℝ)*approx five U V Z k - (w (ix k) : ℝ)*feature five X Y T k ≤
        |(w (ix k) : ℝ)| * 1000/(Q : ℝ) := by
    rw [← mul_sub]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      simpa only [mul_div_assoc] using
        (mul_le_mul_of_nonneg_left (approx_error five U V Z X Y T hU hV hZ hb hY k)
          (abs_nonneg (w (ix k) : ℝ))))
  have hs' := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 14))) => he k)
  rw [Finset.sum_sub_distrib] at hs'
  unfold margin dual
  linarith only [ho,hs']

end Sphere4Small16
end

-- Sphere4SmallPacked
section
namespace Sphere4SmallPacked
open Sphere4Packed Sphere4SmallTable
open Sphere4D7Core (sign bit Q lim binary spread diag pad)

abbrev Vec := ℕ → ℤ
def weights (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : ℤ) : Vec
  | 0 => w0
  | 1 => w1
  | 2 => w2
  | 3 => w3
  | 4 => w4
  | 5 => w5
  | 6 => w6
  | 7 => w7
  | 8 => w8
  | 9 => w9
  | 10 => w10
  | 11 => w11
  | 12 => w12
  | 13 => w13
  | 14 => w14
  | _ => w15

def allow (five : Bool) : Vec :=
  if five then weights 110223223 305928902 677321455 1348865285 110223223 305928902 677321455 1348865285 305928902 677321455 1348865285 677321455 1348865285 1348865285 1000 1000
  else weights 131559642 392284951 996976309 2315433099 131559642 392284951 996976309 2315433099 392284951 996976309 2315433099 996976309 2315433099 2315433099 1000 1000

def signed (five s : Bool) (h i : ℕ) : ℤ := sign s i * (F five s h i:ℤ)
def ext (five s : Bool) (h i : ℕ) : ℕ := if i ≤ 4 then F five s h i else 1
def n (five : Bool) : ℤ := if five then 20 else 14
def c (five : Bool) : ℤ := if five then 35 else 3

def mom (five : Bool) (Z : ℕ → ℤ) (i j : ℕ) : ℤ :=
  if (i,j) = (0,2) ∨ (i,j) = (2,0) then (if five then 154 else 12)*Q
  else if (i,j) = (1,1) then (if five then 154 else 12)*Z 1
  else if (i,j) = (0,4) ∨ (i,j) = (4,0) then (if five then 66 else 6)*Q
  else if (i,j) = (1,3) ∨ (i,j) = (3,1) then (if five then 66 else 6)*Z 1
  else if (i,j) = (2,2) then (if five then 22 else 2)*(Q+2*Z 2)
  else 0
def target (five : Bool) (Z : ℕ → ℤ) (i j : ℕ) : ℤ :=
  mom five Z i j - c five*(Z i+Z j)

def coeff (five : Bool) (w : Vec) (Z : ℕ → ℤ) (a b σ : Bool) (degA degB ε K : ℤ) (L : Vec) : ℤ :=
  -Q*(4*w 0*target five Z 0 1 +
    8*w 1*target five Z 0 2 +
    16*w 2*target five Z 0 3 +
    32*w 3*target five Z 0 4 +
    4*w 4*target five Z 1 0 +
    8*w 5*target five Z 1 1 +
    16*w 6*target five Z 1 2 +
    32*w 7*target five Z 1 3 +
    8*w 8*target five Z 2 0 +
    16*w 9*target five Z 2 1 +
    32*w 10*target five Z 2 2 +
    16*w 11*target five Z 3 0 +
    32*w 12*target five Z 3 1 +
    32*w 13*target five Z 4 0) +
  c five*Q^2*(w 14*(n five*(bit a+bit b)-(degA+degB-2*bit σ)) +
    2*w 15*(n five*(bit a-bit b)-(degA-degB))) +
  2*c five*ε*Q^2*(n five*bit a*bit b-K) -
  2*c five*n five*Q*(|w 0| * L 0 + |w 1| * L 1 + |w 2| * L 2 + |w 3| * L 3 + |w 4| * L 4 + |w 5| * L 5 + |w 6| * L 6 + |w 7| * L 7 + |w 8| * L 8 + |w 9| * L 9 + |w 10| * L 10 + |w 11| * L 11 + |w 12| * L 12 + |w 13| * L 13 + |w 14| * L 14 + |w 15| * L 15)

def poly (five : Bool) (w : Vec) (Z : ℕ → ℤ) (a b σ : Bool) (degA degB ε K : ℤ) (L : Vec) : Poly :=
  [(coeff five w Z a b σ degA degB ε K L - 1,5,5),
    (4*n five*c five*w 0*sign a 0*sign b 1,0,1),
    (8*n five*c five*w 1*sign a 0*sign b 2,0,2),
    (16*n five*c five*w 2*sign a 0*sign b 3,0,3),
    (32*n five*c five*w 3*sign a 0*sign b 4,0,4),
    (4*n five*c five*w 4*sign a 1*sign b 0,1,0),
    (8*n five*c five*w 5*sign a 1*sign b 1,1,1),
    (16*n five*c five*w 6*sign a 1*sign b 2,1,2),
    (32*n five*c five*w 7*sign a 1*sign b 3,1,3),
    (8*n five*c five*w 8*sign a 2*sign b 0,2,0),
    (16*n five*c five*w 9*sign a 2*sign b 1,2,1),
    (32*n five*c five*w 10*sign a 2*sign b 2,2,2),
    (16*n five*c five*w 11*sign a 3*sign b 0,3,0),
    (32*n five*c five*w 12*sign a 3*sign b 1,3,1),
    (32*n five*c five*w 13*sign a 4*sign b 0,4,0)]

def powers (five s : Bool) (h d i : ℕ) : ℕ :=
  if i = 0 then 1000000000000*((2^(16*d)-1)/(2^d-1))
  else if i ≤ 4 then
    let a := packed five s i
    spread 44 d (((a ||| (a <<< (44*period five))) >>> (44*h)) % 2^704)
  else (2^(16*d)-1)/(2^d-1)

def covers (five : Bool) (d h : ℕ) (s : Bool) : Bool :=
  (List.range 5).all fun r =>
    powers five s h d r == pack d 16 (fun i => ext five s ((h+i)%period five) r)

def alignRow (five : Bool) (h : ℕ) : Bool :=
  covers five 2320 h false && covers five 2320 h true &&
  covers five 145 h false && covers five 145 h true &&
  (List.range 5).all fun i =>
      decide (F five false h i ≤ 1000000000000 ∧
              F five true h i ≤ 1000000000000)
end Sphere4SmallPacked
end

-- Sphere4SmallFast
section
namespace Sphere4SmallPacked
open Sphere4Packed Sphere4SmallTable
open Sphere4D7Core (sign bit Q lim binary spread diag pad)

structure Rows where
  m000 : ℕ
  m001 : ℕ
  m010 : ℕ
  m011 : ℕ
  m110 : ℕ
  m111 : ℕ

def bits (M : Rows) (u v s : Bool) : ℕ :=
  if u && v then (if s then M.m111 else M.m110)
  else if u || v then (if s then M.m011 else M.m010)
  else (if s then M.m001 else M.m000)

def deg (five u : Bool) : ℤ := (if five then 8 else 6) + (if u then 1 else 0)

def guarded (five u v : Bool) := (!five && !u && !v)
def guard (five u v : Bool) (U V Z : ℕ → ℤ) : ℤ :=
  if guarded five u v then
    305*Q^3 + 576*U 1*V 1*Z 1 - 288*Q^2*(U 2 + V 2 + Z 2)
  else 0

def gramPoly (five u v a b : Bool) (Z : ℕ → ℤ) : Poly :=
  if guarded five u v then
    [(305*Q^3-288*Q^2*Z 2,5,5), (576*sign a 1*sign b 1*Z 1,1,1),
     (-(288*Q^2),2,5), (-(288*Q^2),5,2)]
  else []

def neval (five : Bool) (w : Vec) (Z : ℕ → ℤ) (a b σ : Bool) (degA degB ε K : ℤ)
    (L : Vec) (A B : ℕ → ℕ) : ℕ :=
  (-(coeff five w Z a b σ degA degB ε K L - 1)).toNat * (A 5 * B 5) +
    (-(4*n five*c five*w 0*sign a 0*sign b 1)).toNat * (A 0 * B 1) +
    (-(8*n five*c five*w 1*sign a 0*sign b 2)).toNat * (A 0 * B 2) +
    (-(16*n five*c five*w 2*sign a 0*sign b 3)).toNat * (A 0 * B 3) +
    (-(32*n five*c five*w 3*sign a 0*sign b 4)).toNat * (A 0 * B 4) +
    (-(4*n five*c five*w 4*sign a 1*sign b 0)).toNat * (A 1 * B 0) +
    (-(8*n five*c five*w 5*sign a 1*sign b 1)).toNat * (A 1 * B 1) +
    (-(16*n five*c five*w 6*sign a 1*sign b 2)).toNat * (A 1 * B 2) +
    (-(32*n five*c five*w 7*sign a 1*sign b 3)).toNat * (A 1 * B 3) +
    (-(8*n five*c five*w 8*sign a 2*sign b 0)).toNat * (A 2 * B 0) +
    (-(16*n five*c five*w 9*sign a 2*sign b 1)).toNat * (A 2 * B 1) +
    (-(32*n five*c five*w 10*sign a 2*sign b 2)).toNat * (A 2 * B 2) +
    (-(16*n five*c five*w 11*sign a 3*sign b 0)).toNat * (A 3 * B 0) +
    (-(32*n five*c five*w 12*sign a 3*sign b 1)).toNat * (A 3 * B 1) +
    (-(32*n five*c five*w 13*sign a 4*sign b 0)).toNat * (A 4 * B 0)

def peval (five : Bool) (w : Vec) (Z : ℕ → ℤ) (a b σ : Bool) (degA degB ε K : ℤ)
    (L : Vec) (A B : ℕ → ℕ) : ℕ :=
  (coeff five w Z a b σ degA degB ε K L - 1).toNat * (A 5 * B 5) +
    (4*n five*c five*w 0*sign a 0*sign b 1).toNat * (A 0 * B 1) +
    (8*n five*c five*w 1*sign a 0*sign b 2).toNat * (A 0 * B 2) +
    (16*n five*c five*w 2*sign a 0*sign b 3).toNat * (A 0 * B 3) +
    (32*n five*c five*w 3*sign a 0*sign b 4).toNat * (A 0 * B 4) +
    (4*n five*c five*w 4*sign a 1*sign b 0).toNat * (A 1 * B 0) +
    (8*n five*c five*w 5*sign a 1*sign b 1).toNat * (A 1 * B 1) +
    (16*n five*c five*w 6*sign a 1*sign b 2).toNat * (A 1 * B 2) +
    (32*n five*c five*w 7*sign a 1*sign b 3).toNat * (A 1 * B 3) +
    (8*n five*c five*w 8*sign a 2*sign b 0).toNat * (A 2 * B 0) +
    (16*n five*c five*w 9*sign a 2*sign b 1).toNat * (A 2 * B 1) +
    (32*n five*c five*w 10*sign a 2*sign b 2).toNat * (A 2 * B 2) +
    (16*n five*c five*w 11*sign a 3*sign b 0).toNat * (A 3 * B 0) +
    (32*n five*c five*w 12*sign a 3*sign b 1).toNat * (A 3 * B 1) +
    (32*n five*c five*w 13*sign a 4*sign b 0).toNat * (A 4 * B 0)

def periods (five : Bool) : ℕ := if five then 12 else 18

def mixMask (M : Rows) (u v a b : Bool) (h l : ℕ → ℕ) (f : Bool) : ℕ :=
  let A := pack 2320 16 (fun i => binary (bits M u f a) (h i))
  let B := pack 145 16 (fun i => binary (bits M v f b) (l i))
  diag &&& (2^144*(A*B))

def chunk (five : Bool) (M : Rows) (u v a b : Bool) (j n : ℕ) (g : Poly)
    (pos neg : (ℕ → ℕ) → (ℕ → ℕ) → ℕ) : Bool :=
  let h := fun i => (16*n+i+j)%period five
  let l := fun i => (16*n+i)%period five
  let A := fun r => powers five a (h 0) 2320 r
  let B := fun r => powers five b (l 0) 145 r
  let union := (mixMask M u v a b h l false) ||| (mixMask M u v a b h l true)
  let mask := union &&& (pad + evalNat false A B g - evalNat true A B g)
  (mask == 0) || ((mask &&& (pad + pos A B - neg A B)) == mask)

def run (five : Bool) (M : Rows) (u v a b σ : Bool) (j : ℕ) (w : Vec) (ε K : ℤ) : Bool :=
  let Z := signed five σ j
  let g := gramPoly five u v a b Z
  bound 144 lim lim (poly five w Z a b σ (deg five u) (deg five v) ε K (allow five)) &&
  bound 144 lim lim g &&
  (List.range (periods five)).all (fun r => chunk five M u v a b j r g
    (peval five w Z a b σ (deg five u) (deg five v) ε K (allow five))
    (neval five w Z a b σ (deg five u) (deg five v) ε K (allow five)))

def both (five : Bool) (M : Rows) (u v a b σ : Bool) (j : ℕ) (ε cut : ℤ) (wp wm : Vec) : Bool :=
  run five M u v a b σ j wp ε cut && run five M u v a b σ j wm (-ε) (cut+1)
def pairOK (five : Bool) (M : Rows) (u v σ : Bool) (j : ℕ) (ε cut : ℤ) (wp wm : Vec) : Bool :=
  both five M u v false false σ j ε cut wp wm &&
  both five M u v false true σ j ε cut wp wm &&
  both five M u v true false σ j ε cut wp wm &&
  both five M u v true true σ j ε cut wp wm
def cellOK (five : Bool) (M : Rows) (u v σ : Bool) (k : ℕ) (ε cut : ℤ) (wp wm : Vec) : Bool :=
  pairOK five M u v σ k ε cut wp wm && pairOK five M u v σ (k+1) ε cut wp wm
end Sphere4SmallPacked
end

-- Sphere4SmallAlign
section
namespace Sphere4SmallPacked
open Sphere4Packed Sphere4SmallTable

def alignChunk (five : Bool) (n : ℕ) : Bool :=
  (List.range 12).all fun i => alignRow five (n*12+i)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse0 : alignChunk false 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse1 : alignChunk false 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def pfalse2 : alignChunk false 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse3 : alignChunk false 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse4 : alignChunk false 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse5 : alignChunk false 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def pfalse6 : alignChunk false 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse7 : alignChunk false 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse8 : alignChunk false 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse9 : alignChunk false 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def pfalse10 : alignChunk false 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse11 : alignChunk false 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse12 : alignChunk false 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse13 : alignChunk false 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def pfalse14 : alignChunk false 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse15 : alignChunk false 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse16 : alignChunk false 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse17 : alignChunk false 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def pfalse18 : alignChunk false 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse19 : alignChunk false 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse20 : alignChunk false 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse21 : alignChunk false 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def pfalse22 : alignChunk false 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem pfalse23 : alignChunk false 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem afalse : (List.range 24).all (alignChunk false) = true := by
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] : List ℕ).all (alignChunk false) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,pfalse0,pfalse1,pfalse2,pfalse3,pfalse4,pfalse5,pfalse6,pfalse7,pfalse8,pfalse9,pfalse10,pfalse11,pfalse12,pfalse13,pfalse14,pfalse15,pfalse16,pfalse17,pfalse18,pfalse19,pfalse20,pfalse21,pfalse22,pfalse23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem ptrue0 : alignChunk true 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem ptrue1 : alignChunk true 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def ptrue2 : alignChunk true 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem ptrue3 : alignChunk true 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem ptrue4 : alignChunk true 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem ptrue5 : alignChunk true 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def ptrue6 : alignChunk true 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem ptrue7 : alignChunk true 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem ptrue8 : alignChunk true 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem ptrue9 : alignChunk true 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def ptrue10 : alignChunk true 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem ptrue11 : alignChunk true 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem ptrue12 : alignChunk true 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem ptrue13 : alignChunk true 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def ptrue14 : alignChunk true 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem atrue : (List.range 15).all (alignChunk true) = true := by
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List ℕ).all (alignChunk true) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,ptrue0,ptrue1,ptrue2,ptrue3,ptrue4,ptrue5,ptrue6,ptrue7,ptrue8,ptrue9,ptrue10,ptrue11,ptrue12,ptrue13,ptrue14]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem align_good (five : Bool) (h : ℕ) (hh : h < period five) : alignRow five h=true := by
  have g : alignChunk five (h/12) = true := by
    cases five
    · change h<288 at hh
      exact List.all_eq_true.mp afalse _ (List.mem_range.mpr (by omega))
    · change h<180 at hh
      exact List.all_eq_true.mp atrue _ (List.mem_range.mpr (by omega))
  have f := List.all_eq_true.mp g (h%12) (List.mem_range.mpr (by omega))
  simpa only [show h/12*12+h%12=h by omega] using f

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem align_left (five : Bool) (h : ℕ) (hh : h < period five) (s : Bool) :
    covers five 2320 h s=true := by
  have H := align_good five h hh
  simp only [alignRow, Bool.and_eq_true] at H
  cases s
  · exact H.1.1.1.1
  · exact H.1.1.1.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem align_right (five : Bool) (h : ℕ) (hh : h < period five) (s : Bool) :
    covers five 145 h s=true := by
  have H := align_good five h hh
  simp only [alignRow, Bool.and_eq_true] at H
  cases s
  · exact H.1.1.2
  · exact H.1.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem align_bound (five s : Bool) (h : ℕ) (hh : h < period five) (i : ℕ) (hi : i≤4) :
    F five s h i ≤ 1000000000000 := by
  have H := align_good five h hh
  simp only [alignRow, Bool.and_eq_true] at H
  have U := of_decide_eq_true (List.all_eq_true.mp H.2 i (List.mem_range.mpr (by omega)))
  cases s
  · exact U.1
  · exact U.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem powers_agree (five : Bool) (d h : ℕ) (s : Bool) (hcov : covers five d h s=true) (r : ℕ)
    (hd : d=145 ∨ d=2320) :
    powers five s h d r = pack d 16 (fun i => ext five s ((h+i)%period five) r) := by
  by_cases hr : r ≤ 4
  · exact eq_of_beq (List.all_eq_true.mp hcov r (List.mem_range.mpr (by omega)))
  · have hne : r ≠ 0 := by omega
    simp only [powers,ext,if_neg hne,if_neg hr]
    rcases hd with rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem ext_bound (five s : Bool) (h : ℕ) (hh : h < period five) (i : ℕ) :
    ext five s h i ≤ Sphere4D7Core.lim i := by
  by_cases hr : i ≤ 4
  · simp only [Sphere4D7Core.lim,ext,if_pos hr]
    exact (align_bound five s h hh i hr).trans (by decide)
  · simp [Sphere4D7Core.lim,ext,hr]
end Sphere4SmallPacked
end

-- Sphere4SmallLayers
section
open scoped BigOperators
namespace Sphere4SmallLayers

open Sphere4SmallPacked Sphere4SmallTable
open Sphere4D7Core (binary)

def allowed (five : Bool) (M : Rows) (u v s : Bool) (x : ℝ) : Prop :=
  ∃ k : Fin (radius five), binary (bits M u v s) k.val = 1 ∧
    ∃ z : ℤ, ∃ o : Bool,
    let y := if o then -(x - (period five : ℝ)*(z : ℝ)) else x - (period five : ℝ)*(z : ℝ)
    (k.val : ℝ) ≤ y ∧ y ≤ (k.val : ℝ)+1

def liveNode (five : Bool) (M : Rows) (u v s : Bool) (h : Fin (period five)) : Prop :=
  ∃ k : Fin (radius five), binary (bits M u v s) k.val = 1 ∧
    (h.val=k.val ∨ h.val=k.val+1 ∨ h.val=period five-k.val ∨ h.val=period five-1-k.val)

def node (five : Bool) (j : ℤ) : Fin (period five) :=
  ⟨(j % (period five : ℤ)).toNat, by cases five <;> norm_num [period,radius] <;> omega⟩

private theorem choose_cell (r : ℕ) (hr : 0 < r) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ r) :
    ∃ k : Fin r, (k.val : ℝ) ≤ y ∧ y ≤ (k.val : ℝ)+1 := by
  by_cases e : y = r
  · have er : ((r-1 : ℕ) : ℝ) = (r:ℝ)-1 := by push_cast [Nat.one_le_iff_ne_zero.mpr (by omega : r ≠ 0)]; ring
    exact ⟨⟨r-1,by omega⟩,by dsimp; linarith,by dsimp; linarith⟩
  have hy'' : y < r := lt_of_le_of_ne hy' e
  have hk0 : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy
  have hk1 : ⌊y⌋ < (r : ℤ) := Int.floor_lt.mpr (by simpa using hy'')
  have hc : (⌊y⌋.toNat : ℝ) = (⌊y⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
  refine ⟨⟨⌊y⌋.toNat,by omega⟩,hc.le.trans (Int.floor_le y),?_⟩
  rw [hc]
  exact (Int.lt_floor_add_one y).le

theorem allowed_full (five : Bool) (M : Rows)
    (hM : ∀ u v s (k : Fin (radius five)), binary (bits M u v s) k.val=1)
    (u v s : Bool) (x : ℝ) : allowed five M u v s x := by
  let r : ℝ := radius five
  let p : ℝ := period five
  have rp : 0 < r := by cases five <;> norm_num [r,radius]
  have pp : 0 < p := by cases five <;> norm_num [p,period,radius]
  have he : p = 2*r := by cases five <;> norm_num [p,r,period,radius]
  let z : ℤ := ⌊x / p⌋
  have hlo : (z : ℝ)*p ≤ x := (le_div_iff₀ pp).mp (Int.floor_le _)
  have hhi : x < ((z : ℝ)+1)*p := (div_lt_iff₀ pp).mp (Int.lt_floor_add_one _)
  have hh : ((z : ℝ)+1)*p = p*(z : ℝ)+p := by ring
  rw [hh] at hhi
  by_cases e : x-p*(z : ℝ) ≤ r
  · obtain ⟨k,hl,hu⟩ := choose_cell (radius five) (by cases five <;> decide)
      (x-p*(z : ℝ)) (by linarith [mul_comm p (z : ℝ)]) e
    exact ⟨k,hM u v s k,z,false,hl,hu⟩
  · have er : p*((z+1 : ℤ) : ℝ) = p*(z : ℝ)+p := by push_cast; ring
    obtain ⟨k,hl,hu⟩ := choose_cell (radius five) (by cases five <;> decide)
      (-(x-p*((z+1 : ℤ) : ℝ))) (by rw [er]; linarith) (by rw [er]; linarith)
    exact ⟨k,hM u v s k,z+1,true,hl,hu⟩

theorem all_forbidden (five : Bool) (M : Rows)
    (hM : ∀ u v s (k : Fin (radius five)), binary (bits M u v s) k.val=0)
    (u v s : Bool) (x : ℝ) : ¬ allowed five M u v s x := by
  rintro ⟨k,hk,-⟩
  rw [hM] at hk
  omega

private theorem live_end (five : Bool) (M : Rows) (u v s : Bool)
    (k : Fin (radius five)) (hk : binary (bits M u v s) k.val=1) (a z : ℤ) (o : Bool)
    (ha : (k.val : ℤ) ≤ (if o then -(a-(period five : ℤ)*z) else a-(period five : ℤ)*z))
    (hb : (if o then -(a-(period five : ℤ)*z) else a-(period five : ℤ)*z) ≤ (k.val : ℤ)+1) :
    liveNode five M u v s (node five a) := by
  refine ⟨k,hk,?_⟩
  have hk' := k.isLt
  change ((a % (period five : ℤ)).toNat = k.val ∨ (a % (period five : ℤ)).toNat = k.val+1 ∨
    (a % (period five : ℤ)).toNat = period five-k.val ∨
    (a % (period five : ℤ)).toNat = period five-1-k.val)
  cases five <;> cases o <;> norm_num [radius,period] at ha hb hk' ⊢ <;> omega

theorem supported_live (five : Bool) (M : Rows) (u v s : Bool)
    (w : Fin 3 → ℝ) (a : Fin 3 → ℤ) (x : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i,w i=1)
    (hx : ∑ i,w i*(a i : ℝ)=x) (ha : ∀ i j, a i-a j≤1)
    (hm : allowed five M u v s x) (i : Fin 3) (hi : 0< w i) :
    liveNode five M u v s (node five (a i)) := by
  obtain ⟨k,hk,z,o,left,right⟩ := hm
  let p : ℤ := period five
  let av (j : Fin 3) : ℤ := if o then -(a j-p*z) else a j-p*z
  have hv : ∀ i j, av i-av j≤1 := by
    intro i j
    have h₁ := ha i j
    have h₂ := ha j i
    cases o <;> simp [av] <;> omega
  have eh : ∑ j,w j*(av j : ℝ) =
      (if o then -(x-(period five : ℝ)*(z : ℝ)) else x-(period five : ℝ)*(z : ℝ)) := by
    cases o <;> simp [av,p,mul_sub,hx,Finset.sum_sub_distrib,← Finset.sum_mul,h1]
  have left' : ((k.val : ℤ) : ℝ) ≤
      (if o then -(x-(period five : ℝ)*(z : ℝ)) else x-(period five : ℝ)*(z : ℝ)) := by
    push_cast; exact left
  have right' : (if o then -(x-(period five : ℝ)*(z : ℝ)) else x-(period five : ℝ)*(z : ℝ)) ≤
      (((k.val : ℤ)+1 : ℤ) : ℝ) := by push_cast; exact right
  obtain ⟨l,r⟩ := Sphere4Grid.supported_inside_strip w av _ hw h1 eh hv left' right' i hi
  exact live_end five M u v s k hk (a i) z o l r

theorem node_add_slot (five : Bool) (u v : ℤ) (j : ℕ) (hj : v-u = (j : ℤ)) :
    (node five v).val = ((node five u).val+j) % period five := by
  cases five <;> simp [node,radius,period] <;> omega

theorem allowed_translate (five : Bool) (M : Rows) (u v s : Bool) (x : ℝ) (r : ℤ)
    (h : allowed five M u v s x) : allowed five M u v s (x+(period five : ℝ)*(r : ℝ)) := by
  obtain ⟨k,hk,z,o,l,u'⟩ := h
  have e : x+(period five : ℝ)*(r : ℝ)-(period five : ℝ)*((z+r : ℤ) : ℝ) =
      x-(period five : ℝ)*(z : ℝ) := by push_cast; ring
  exact ⟨k,hk,z+r,o,by simpa only [e] using l,by simpa only [e] using u'⟩

theorem allowed_neg (five : Bool) (M : Rows) (u v s : Bool) (x : ℝ)
    (h : allowed five M u v s x) : allowed five M u v s (-x) := by
  obtain ⟨k,hk,z,o,l,u'⟩ := h
  have e : -x-(period five : ℝ)*((-z : ℤ) : ℝ) = -(x-(period five : ℝ)*(z : ℝ)) := by push_cast; ring
  refine ⟨k,hk,-z,!o,?_,?_⟩ <;> cases o <;>
    simp only [e,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,neg_neg] at l u' ⊢ <;>
    assumption

theorem covered_tri {x y : ℝ} (t : Sphere4Grid.Triangle x y) (five : Bool) (M : Rows)
    (u v f a b : Bool) (c : Fin (radius five)) (hu : allowed five M v f b x)
    (hv : allowed five M u f a y) (hl : (c.val : ℝ) ≤ y-x) (hr : y-x ≤ (c.val : ℝ)+1)
    (i : Fin 3) (hi : 0 < t.w i) :
    liveNode five M u f a (node five (t.v i)) ∧ liveNode five M v f b (node five (t.u i)) ∧
    (t.v i-t.u i = (c.val : ℤ) ∨ t.v i-t.u i = (c.val : ℤ)+1) := by
  refine ⟨supported_live five M u f a t.w t.v y t.nonneg t.sum_w t.sum_v t.v_width hv i hi,
    supported_live five M v f b t.w t.u x t.nonneg t.sum_w t.sum_u t.u_width hu i hi,?_⟩
  have hl' : ((c.val : ℤ) : ℝ) ≤ y-x := by exact_mod_cast hl
  have hr' : y-x ≤ (((c.val : ℤ)+1 : ℤ) : ℝ) := by push_cast; exact hr
  obtain ⟨l,r⟩ := Sphere4Grid.supported_inside_strip t.w (fun j => t.v j-t.u j) (y-x)
    t.nonneg t.sum_w t.sum_diff t.diff_width hl' hr' i hi
  omega

theorem supported_close (w : Fin 3 → ℝ) (a : Fin 3 → ℤ) (x : ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i,w i=1) (hx : ∑ i,w i*(a i : ℝ)=x)
    (ha : ∀ i j,a i-a j≤1) (i : Fin 3) (hi : 0< w i) :
    |(a i : ℝ)-x| ≤ 1 := by
  obtain ⟨l,r⟩ := Sphere4Grid.supported_inside_strip w a x hw h1 hx ha
    (Int.floor_le x) (by push_cast; exact (Int.lt_floor_add_one x).le) i hi
  have hL : (⌊x⌋ : ℝ) ≤ (a i : ℝ) := by exact_mod_cast l
  have hR : (a i : ℝ) ≤ (⌊x⌋ : ℝ)+1 := by exact_mod_cast r
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x],by linarith [Int.floor_le x]⟩

open Sphere4Small16 (D N dual W)

noncomputable def width (five : Bool) : ℝ := Real.pi/(radius five : ℝ)
noncomputable def gram (five b : Bool) (x : ℝ) : ℝ :=
  ((if b then -1 else 1) * Real.sqrt (D five+3-(4*(D five+2)/D five)*Real.cos (width five*x))-1)/(D five+2)

def gramDet (X Y Z : ℝ) : ℝ := 1 + 2*X*Y*Z-X^2-Y^2-Z^2

def CellSound (five : Bool) (M : Rows) (u v σ : Bool) (c : Fin (radius five))
    (wp wm : W) (ε cut : ℤ) : Prop :=
  ∀ (f a b : Bool) (x y : ℝ), allowed five M v f b x → allowed five M u f a y →
    (c.val : ℝ) ≤ y-x → y-x ≤ (c.val : ℝ)+1 →
    let X := gram five a y
    let Y := gram five b x
    let Z := gram five σ (y-x)
    0 ≤ gramDet X Y Z →
    0 < dual five wp X Y Z a b σ (deg five u) (deg five v) ε cut ∧
    0 < dual five wm X Y Z a b σ (deg five u) (deg five v) (-ε) (cut+1)

def StepSound (five : Bool) (M M' : Rows) : Prop :=
  ∀ u v σ (c : Fin (radius five)), (u=true → v=true) →
    binary (bits M u v σ) c.val=1 → binary (bits M' u v σ) c.val=0 →
    ∃ (wp wm : W) (ε cut : ℤ), 0<ε ∧ CellSound five M u v σ c wp wm ε cut

theorem bits_comm (M : Rows) (u v s : Bool) : bits M u v s = bits M v u s := by
  cases u <;> cases v <;> rfl

theorem allowed_comm (five : Bool) (M : Rows) (u v s : Bool) (x : ℝ) :
    allowed five M u v s x ↔ allowed five M v u s x := by
  unfold allowed
  rw [bits_comm M u v s]

theorem gram_neg (five b : Bool) (x : ℝ) : gram five b (-x) = gram five b x := by
  unfold gram
  rw [mul_neg,Real.cos_neg]

theorem gram_translate (five b : Bool) (x : ℝ) (z : ℤ) :
    gram five b (x+(period five : ℝ)*(z : ℝ)) = gram five b x := by
  have e : width five*(x+(period five : ℝ)*(z : ℝ)) =
      width five*x+(z : ℝ)*(2*Real.pi) := by
    cases five <;> norm_num [width,period,radius] <;> ring
  unfold gram
  rw [e,Real.cos_add_int_mul_two_pi]

theorem gram_node (five b : Bool) (j : ℤ) :
    gram five b (node five j).val = gram five b j := by
  have hp : (period five : ℤ) ≠ 0 := by cases five <;> decide
  have h₁ := Int.emod_nonneg j hp
  have e : ((node five j).val : ℤ) = j % (period five : ℤ) := Int.toNat_of_nonneg h₁
  have ev : j = ((node five j).val : ℤ)+(period five : ℤ)*(j/(period five : ℤ)) := by
    cases five <;> norm_num [period,radius] at e ⊢ <;> omega
  have er : (j : ℝ) = ((node five j).val : ℝ)+(period five : ℝ)*((j/(period five : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast ev
  rw [er,gram_translate]

end Sphere4SmallLayers
end

-- Sphere4SmallCoreScore
section
namespace Sphere4SmallPacked

open Sphere4D7Core (sign)

def finW (w : Vec) : Sphere4Small16.W := fun i => w i.val

theorem eval_score (five : Bool) (w : Vec) (Z : ℕ → ℤ) (a b σ : Bool)
    (degA degB ε K : ℤ) (L : Vec) (h l : ℕ) :
    Sphere4Packed.evalInt (ext five a h) (ext five b l)
      (poly five w Z a b σ degA degB ε K L) =
      Sphere4Small16.score five (finW w) (signed five a h) (signed five b l)
        Z a b σ degA degB ε K (finW L) - 1 := by
  have hn : Sphere4Small16.n five = n five := rfl
  have hc : Sphere4Small16.c five = c five := rfl
  have ht (i j : ℕ) : Sphere4Small16.target five Z i j = target five Z i j := rfl
  have hb (s : Bool) : Sphere4Small16.bit s = Sphere4D7Core.bit s := rfl
  have hQ : Sphere4Small16.Q = Sphere4D7Core.Q := rfl
  simp only [Sphere4Packed.evalInt,poly,coeff,ext,signed,Sphere4Small16.score,
    Sphere4Small16.P,Sphere4Small16.ix,finW,Fin.sum_univ_succ,Fin.sum_univ_zero,
    hn,hc,ht,hb,hQ]
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring

theorem signed_eq (five s : Bool) (h i : ℕ) :
    signed five s h i = (if s then -1 else (1:ℤ))^i * (Sphere4SmallTable.F five s h i : ℤ) := by
  unfold signed
  congr 1
  cases s
  · simp [sign]
  · have hi : i%2=0 ∨ i%2=1 := by omega
    have e : (-1:ℤ)^i = (-1:ℤ)^(i%2) := neg_one_pow_eq_pow_mod_two i
    simp only [Bool.true_and, if_true, sign]
    rw [e]
    rcases hi with h0|h1
    · simp [h0]
    · simp [h1]

end Sphere4SmallPacked
end

-- Sphere4SmallStagesData
section
namespace Sphere4SmallStages

open Sphere4SmallPacked Sphere4SmallTable
open Sphere4D7Core (binary)

structure Cell where
  u : Bool
  v : Bool
  σ : Bool
  k : ℕ
  ε : ℤ
  cut : ℤ
  wp : Vec
  wm : Vec

structure Stage where
  old : Rows
  live : Rows
  cells : List Cell

def cellCertified (five : Bool) (live : Rows) (c : Cell) : Bool :=
  cellOK five live c.u c.v c.σ c.k c.ε c.cut c.wp c.wm

def stageCertified (five : Bool) (s : Stage) : Bool := s.cells.all (cellCertified five s.live)

def hasBit (x k : ℕ) : Bool := decide (binary x k = 1)

def sides : List Bool := [false,true]

def endpoints (five : Bool) (k : ℕ) : List ℕ :=
  [k,k+1,period five-k, period five-1-k]

def eligible (c : Cell) (u v σ : Bool) (k : ℕ) : Bool :=
  decide (((c.u = u ∧ c.v = v) ∨ (c.u = v ∧ c.v = u)) ∧
    (c.u = true → c.v = true) ∧ c.σ = σ ∧ c.k = k ∧ 0 < c.ε)

def coveredCell (five : Bool) (s : Stage) (next : Rows) (u v σ : Bool) (k : ℕ) : Bool :=
  if hasBit (bits s.old u v σ) k then
    ((endpoints five k).all (fun h =>
      if h < period five then hasBit (bits s.live u v σ) h else true)) &&
    (hasBit (bits next u v σ) k || s.cells.any (fun c => eligible c u v σ k))
  else true

def coversStep (five : Bool) (s : Stage) (next : Rows) : Bool :=
  sides.all fun u => sides.all fun v => sides.all fun σ =>
    (List.range (radius five)).all (coveredCell five s next u v σ)

end Sphere4SmallStages
end

-- Sphere4SmallStages
section
namespace Sphere4SmallStages

open Sphere4SmallPacked Sphere4SmallTable Sphere4SmallLayers
open Sphere4D7Core (binary)

def LiveCover (five : Bool) (old live : Rows) : Prop :=
  ∀ u v σ (h : Fin (period five)), liveNode five old u v σ h →
    binary (bits live u v σ) h.val = 1

def Bridge (five : Bool) : Prop :=
  ∀ (old live : Rows) (u v σ : Bool) (k : Fin (radius five)) (ε cut : ℤ) (wp wm : Vec),
    LiveCover five old live → 0 < ε →
    cellOK five live u v σ k.val ε cut wp wm = true →
    CellSound five old u v σ k (finW wp) (finW wm) ε cut

private theorem sides_mem (b : Bool) : b ∈ sides := by cases b <;> simp [sides]

private theorem coveredCell_of_covers {five : Bool} {s : Stage} {next : Rows}
    (cov : coversStep five s next = true) (u v σ : Bool) (k : Fin (radius five))
    (hk : binary (bits s.old u v σ) k.val = 1) :
    ((endpoints five k.val).all (fun h =>
      if h < period five then hasBit (bits s.live u v σ) h else true)) = true ∧
    (hasBit (bits next u v σ) k.val || s.cells.any (fun c => eligible c u v σ k.val)) = true := by
  have hu := List.all_eq_true.mp cov u (sides_mem u)
  have hv := List.all_eq_true.mp hu v (sides_mem v)
  have hσ := List.all_eq_true.mp hv σ (sides_mem σ)
  have ha := List.all_eq_true.mp hσ k.val (List.mem_range.mpr k.isLt)
  simpa only [coveredCell,hasBit,hk,decide_true,if_true,Bool.and_eq_true_iff] using ha

theorem liveCover_of_covers {five : Bool} {s : Stage} {next : Rows}
    (cov : coversStep five s next = true) :
    LiveCover five s.old s.live := by
  intro u v σ h hh
  obtain ⟨k,hk,hm⟩ := hh
  have hmem : h.val ∈ endpoints five k.val := by
    simpa only [endpoints,List.mem_cons,List.not_mem_nil,or_false] using hm
  have he := List.all_eq_true.mp (coveredCell_of_covers cov u v σ k hk).1 h.val hmem
  simpa only [if_pos h.isLt,hasBit,decide_eq_true_eq] using he

theorem step_sound (five : Bool) (s : Stage) (next : Rows) (bridge : Bridge five)
    (accepted : stageCertified five s = true) (covered : coversStep five s next = true) :
    StepSound five s.old next := by
  intro u v σ k huv hold hnew
  have h := (coveredCell_of_covers covered u v σ k hold).2
  have hn : hasBit (bits next u v σ) k.val = false := by simp [hasBit,hnew]
  rw [hn,Bool.false_or] at h
  obtain ⟨c,hc,he⟩ := List.any_eq_true.mp h
  have e := of_decide_eq_true he
  change (((c.u = u ∧ c.v = v) ∨ (c.u = v ∧ c.v = u)) ∧
    (c.u = true → c.v = true) ∧ c.σ=σ ∧ c.k=k.val ∧ 0< c.ε) at e
  obtain ⟨hp,hcan,heσ,hek,hε⟩ := e
  have same : c.u = u ∧ c.v = v := by
    rcases hp with ho|hs
    · exact ho
    · cases u <;> cases v <;> simp_all
  have ok := List.all_eq_true.mp accepted c hc
  unfold cellCertified at ok
  rw [same.1,same.2,heσ,hek] at ok
  exact ⟨finW c.wp,finW c.wm,c.ε,c.cut,hε,
    bridge s.old s.live u v σ k c.ε c.cut c.wp c.wm (liveCover_of_covers covered) hε ok⟩

end Sphere4SmallStages
end

-- Sphere4SmallLane
section
namespace Sphere4SmallPacked

open Sphere4Packed
open Sphere4D7Core (Q lim binary diag pad diag_fast pad_fast sign)

theorem lane_bit {t k : ℕ} {p : Poly} {x y : ℕ → ℕ → ℕ} {X Y : ℕ → ℕ}
    (hx : ∀ i < k, ∀ a, x i a ≤ X a)
    (hy : ∀ i < k, ∀ b, y i b ≤ Y b)
    (hb : bound t X Y p = true) (i : ℕ) (hi : i < k) :
    let A := fun r => pack ((t+1)*k) k (fun j => x j r)
    let B := fun r => pack (t+1) k (fun j => y j r)
    (bias t k + evalNat false A B p - evalNat true A B p).testBit
        ((t+1)*k*i+((t+1)*i+t)) = true ↔
    0 ≤ evalInt (x i) (y i) p := by
  dsimp only
  rw [eval_pack _ _ false x y,eval_pack _ _ true x y,evalInt_eq]
  unfold bound at hb
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true hb
  let f := fun i j => evalNat false (x i) (y j) p
  let g := fun i j => evalNat true (x i) (y j) p
  have hf : ∀ i < k, ∀ j < k, f i j < 2^t :=
    fun i hi j hj => lt_of_le_of_lt (evalNat_mono (hx i hi) (hy j hj) _ _) h₁
  have hg : ∀ i < k, ∀ j < k, g i j < 2^t :=
    fun i hi j hj => lt_of_le_of_lt (evalNat_mono (hx i hi) (hy j hj) _ _) h₂
  let F := fun i j => 2^t + f i j - g i j
  have hF : ∀ i < k, ∀ j < k, F i j < 2^(t+1) := by
    intro r hr s hs
    have h := hf r hr s hs
    dsimp [F]
    rw [pow_succ]
    omega
  have e : bias t k + square (t+1) k f = square (t+1) k F + square (t+1) k g := by
    unfold bias
    rw [square_add,square_add]
    apply square_congr
    intro r hr s hs
    have h := hg r hr s hs
    dsimp [F]
    omega
  change (bias t k + square (t+1) k f - square (t+1) k g).testBit _ = true ↔
    0 ≤ (f i i:ℤ) - (g i i:ℤ)
  rw [e,Nat.add_sub_cancel,bit_square hF hi hi (Nat.lt_succ_self t)]
  have hg' := hg i hi i hi
  constructor
  · intro h
    have he := Nat.ge_two_pow_of_testBit h
    dsimp [F] at he
    omega
  · intro h
    apply Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt _ (hF i hi i hi)
    dsimp [F]
    omega

theorem lane_mark {t k : ℕ} {u v : ℕ → ℕ} (hu : ∀ i < k, u i ≤ 1)
    (hv : ∀ i < k, v i ≤ 1) (i : ℕ) (hi : i < k) (hui : u i=1) (hvi : v i=1) :
    (diagMask t k &&& (2^t * (pack ((t+1)*k) k u * pack (t+1) k v))).testBit
      ((t+1)*k*i+((t+1)*i+t)) = true := by
  have hp : 2^t < (2:ℕ)^(t+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self t)
  have hM : ∀ i < k, ∀ j < k, 2^t * (u i * v j) < 2^(t+1) := by
    intro r hr s hs
    have h := Nat.mul_le_mul (hu r hr) (hv s hs)
    have hh : 2^t * (u r * v s) ≤ 2^t := by simpa using Nat.mul_le_mul_left (2^t) h
    exact lt_of_le_of_lt hh hp
  rw [square_outer,square_scale,Nat.testBit_and,test_diag hi,
    bit_square hM hi hi (Nat.lt_succ_self t),hui,hvi,Nat.mul_one,
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (le_refl _) hp,Bool.true_and]

theorem marked_guard {m n g p : ℕ} {f : Bool} {i : ℕ}
    (hmark : (if f then n else m).testBit i = true) (hg : g.testBit i = true)
    (hc : let mask := (m ||| n) &&& g
          ((mask == 0) || ((mask &&& p) == mask)) = true) : p.testBit i = true := by
  have hh : ((m ||| n) &&& g).testBit i = true := by
    rw [Nat.testBit_and,Nat.testBit_or,hg,Bool.and_true]
    cases f <;> simp_all
  rcases Bool.or_eq_true_iff.mp hc with he|he
  · rw [eq_of_beq he] at hh
    simp at hh
  · have eh := congrArg (fun q : ℕ => q.testBit i) (eq_of_beq he)
    rwa [Nat.testBit_and,hh,Bool.true_and] at eh

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
theorem peval_eq (five : Bool) (w : Vec) (Z : ℕ → ℤ) (a b σ : Bool) (degA degB ε K : ℤ)
    (L : Vec) (A B : ℕ → ℕ) :
    peval five w Z a b σ degA degB ε K L A B =
    evalNat false A B (poly five w Z a b σ degA degB ε K L) := by
  simp only [peval,poly,evalNat,Bool.false_eq_true,↓reduceIte,add_assoc,add_zero]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
theorem neval_eq (five : Bool) (w : Vec) (Z : ℕ → ℤ) (a b σ : Bool) (degA degB ε K : ℤ)
    (L : Vec) (A B : ℕ → ℕ) :
    neval five w Z a b σ degA degB ε K L A B =
    evalNat true A B (poly five w Z a b σ degA degB ε K L) := by
  simp only [neval,poly,evalNat,↓reduceIte,add_assoc,add_zero]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
theorem eval_guard (five u v a b : Bool) (Z : ℕ → ℤ) (h l : ℕ) :
    evalInt (ext five a h) (ext five b l) (gramPoly five u v a b Z) =
    guard five u v (signed five a h) (signed five b l) Z := by
  have he (s : Bool) : sign s 2 = 1 := by cases s <;> decide
  by_cases hg : guarded five u v = true
  · simp only [guard,gramPoly,if_pos hg,evalInt,signed,ext,he]
    norm_num
    ring
  · simp only [guard,gramPoly,if_neg hg,evalInt]

end Sphere4SmallPacked
end

-- Sphere4SmallSound
section
namespace Sphere4SmallPacked
open Sphere4Packed Sphere4SmallTable
open Sphere4D7Core (Q lim binary diag pad diag_fast pad_fast sign)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem period_pos (five : Bool) : 0 < period five := by cases five <;> decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
private theorem marked (M : Rows) (u v a b f : Bool) (h l : ℕ → ℕ) (i : ℕ) (hi : i < 16)
    (ha : binary (bits M u f a) (h i)=1) (hb : binary (bits M v f b) (l i)=1) :
    (if f then mixMask M u v a b h l true else mixMask M u v a b h l false).testBit
      (145*16*i+(145*i+144)) = true := by
  have H (x y : ℕ) : binary x y ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hm : (mixMask M u v a b h l f).testBit (145*16*i+(145*i+144)) = true := by
    unfold mixMask
    rw [diag_fast]
    exact lane_mark (t:=144) (k:=16)
      (u:=fun q => binary (bits M u f a) (h q)) (v:=fun q => binary (bits M v f b) (l q))
      (fun _ _ => H _ _) (fun _ _ => H _ _) i hi ha hb
  cases f <;> exact hm

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem chunk_sound (five : Bool) (M : Rows) (u v a b σ f : Bool) (j r : ℕ)
    (w : Vec) (ε K : ℤ)
    (hp : bound 144 lim lim (poly five w (signed five σ j) a b σ (deg five u) (deg five v) ε K (allow five)) = true)
    (hg : bound 144 lim lim (gramPoly five u v a b (signed five σ j)) = true)
    (hc : chunk five M u v a b j r (gramPoly five u v a b (signed five σ j))
       (peval five w (signed five σ j) a b σ (deg five u) (deg five v) ε K (allow five))
       (neval five w (signed five σ j) a b σ (deg five u) (deg five v) ε K (allow five)) = true)
    (i : ℕ) (hi : i < 16)
    (ha : binary (bits M u f a) ((16*r+i+j)%period five)=1)
    (hb : binary (bits M v f b) ((16*r+i)%period five)=1)
    (hguard : 0 ≤ guard five u v (signed five a ((16*r+i+j)%period five))
      (signed five b ((16*r+i)%period five)) (signed five σ j)) :
    0 ≤ evalInt (ext five a ((16*r+i+j)%period five)) (ext five b ((16*r+i)%period five))
      (poly five w (signed five σ j) a b σ (deg five u) (deg five v) ε K (allow five)) := by
  let h := fun i => (16*r+i+j)%period five
  let l := fun i => (16*r+i)%period five
  let x := fun i => ext five a (h i)
  let y := fun i => ext five b (l i)
  have hx : ∀ q < 16, ∀ d, x q d ≤ lim d :=
    fun q _ => ext_bound five a _ (Nat.mod_lt _ (period_pos five))
  have hy : ∀ q < 16, ∀ d, y q d ≤ lim d :=
    fun q _ => ext_bound five b _ (Nat.mod_lt _ (period_pos five))
  have hA : (fun z => powers five a (h 0) 2320 z) =
      (fun z => pack 2320 16 (fun q => x q z)) := by
    funext z
    rw [powers_agree five _ _ _ (align_left five (h 0) (Nat.mod_lt _ (period_pos five)) a) z (Or.inr rfl)]
    apply pack_congr
    intro q hq
    unfold x h
    rw [Nat.add_zero,Nat.mod_add_mod,show 16*r+j+q=16*r+q+j by omega]
  have hB : (fun z => powers five b (l 0) 145 z) =
      (fun z => pack 145 16 (fun q => y q z)) := by
    funext z
    rw [powers_agree five _ _ _ (align_right five (l 0) (Nat.mod_lt _ (period_pos five)) b) z (Or.inl rfl)]
    apply pack_congr
    intro q hq
    unfold y l
    rw [Nat.add_zero,Nat.mod_add_mod]
  rw [← eval_guard] at hguard
  have HG := (lane_bit (t:=144) (k:=16) hx hy hg i hi).mpr hguard
  apply (lane_bit (t:=144) (k:=16) hx hy hp i hi).mp
  have hm := marked M u v a b f h l i hi ha hb
  apply marked_guard hm HG
  simp only [chunk,peval_eq,neval_eq,pad_fast] at hc
  rw [hA,hB] at hc
  exact hc

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
private theorem run_score (five : Bool) (M : Rows) (u v a b σ f : Bool)
    (j : ℕ) (w : Vec) (ε K : ℤ) (h l : ℕ)
    (hl : l < period five) (he : h=(l+j)%period five)
    (ha : binary (bits M u f a) h=1) (hb : binary (bits M v f b) l=1)
    (hg : 0 ≤ guard five u v (signed five a h) (signed five b l) (signed five σ j))
    (hc : run five M u v a b σ j w ε K=true) :
    0 < Sphere4Small16.score five (finW w) (signed five a h) (signed five b l)
      (signed five σ j) a b σ (deg five u) (deg five v) ε K (finW (allow five)) := by
  let r := l/16
  let i := l%16
  have hr : r < periods five := by
    unfold r
    cases five
    · change l < 288 at hl
      change l/16<18; omega
    · change l < 180 at hl
      change l/16<12; omega
  have hi : i < 16 := by unfold i; omega
  have hlr : 16*r+i=l := by unfold r i; omega
  have el : (16*r+i)%period five=l := by rw [hlr,Nat.mod_eq_of_lt hl]
  have eh : (16*r+i+j)%period five=h := by rw [hlr,he]
  simp only [run,Bool.and_eq_true] at hc
  have c := List.all_eq_true.mp hc.2 r (List.mem_range.mpr hr)
  have hp := chunk_sound five M u v a b σ f j r w ε K hc.1.1 hc.1.2 c i hi
    (by rw [eh]; exact ha) (by rw [el]; exact hb) (by rw [eh,el]; exact hg)
  rw [eh,el,eval_score] at hp
  omega

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
theorem cell_scores (five : Bool) (M : Rows) (u v σ : Bool) (k : ℕ)
    (ε cut : ℤ) (wp wm : Vec) (a b f : Bool) (h l j : ℕ)
    (hc : cellOK five M u v σ k ε cut wp wm=true)
    (hl : l< period five) (hj : j=k ∨ j=k+1) (he : h=(l+j)%period five)
    (ha : binary (bits M u f a) h=1) (hb : binary (bits M v f b) l=1)
    (hg : 0 ≤ guard five u v (signed five a h) (signed five b l) (signed five σ j)) :
    0 < Sphere4Small16.score five (finW wp) (signed five a h) (signed five b l)
      (signed five σ j) a b σ (deg five u) (deg five v) ε cut (finW (allow five)) ∧
    0 < Sphere4Small16.score five (finW wm) (signed five a h) (signed five b l)
      (signed five σ j) a b σ (deg five u) (deg five v) (-ε) (cut+1) (finW (allow five)) := by
  unfold cellOK at hc
  have hp : pairOK five M u v σ j ε cut wp wm=true := by
    rcases hj with rfl|rfl
    · exact (Bool.and_eq_true_iff.mp hc).1
    · exact (Bool.and_eq_true_iff.mp hc).2
  have hv : both five M u v a b σ j ε cut wp wm=true := by
    simp only [pairOK,Bool.and_eq_true] at hp
    cases a <;> cases b
    · exact hp.1.1.1
    · exact hp.1.1.2
    · exact hp.1.2
    · exact hp.2
  unfold both at hv
  exact ⟨run_score five M u v a b σ f j _ _ _ h l hl he ha hb hg (Bool.and_eq_true_iff.mp hv).1,
    run_score five M u v a b σ f j _ _ _ h l hl he ha hb hg (Bool.and_eq_true_iff.mp hv).2⟩
end Sphere4SmallPacked
end

-- Sphere4SmallGram
section
open scoped BigOperators
namespace Sphere4SmallGram

open Sphere4Projection Sphere4SmallPacked
private abbrev Q := Sphere4D7Core.Q

theorem gram_nonnegative {ν : Type*} [Fintype ν] (x y z : ν → ℝ)
    (hx : (∑ a, (x a)^2)=1) (hy : (∑ a, (y a)^2)=1) (hz : (∑ a, (z a)^2)=1) :
    0 ≤ 1+2*dot x y*dot x z*dot y z-(dot x y)^2-(dot x z)^2-(dot y z)^2 := by
  let a := dot x y
  let b := dot x z
  let c := dot y z
  let u j := y j-a*x j
  let v j := z j-b*x j
  have hxy : ∑ j, x j*y j = a := rfl
  have hxz : ∑ j, x j*z j = b := rfl
  have hyz : ∑ j, y j*z j = c := rfl
  have e₁ (j : ν) : (u j)^2 = (y j)^2 - (2*a)*(x j*y j)+a^2*(x j)^2 := by dsimp [u]; ring
  have e₂ (j : ν) : (v j)^2 = (z j)^2 - (2*b)*(x j*z j)+b^2*(x j)^2 := by dsimp [v]; ring
  have e₃ (j : ν) : u j*v j = y j*z j - a*(x j*z j) - b*(x j*y j)+a*b*(x j)^2 := by
    dsimp [u,v]; ring
  have h₁ : (∑ j, (u j)^2)=1-a^2 := by
    simp only [e₁,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hx,hy,hxy]
    ring
  have h₂ : (∑ j, (v j)^2)=1-b^2 := by
    simp only [e₂,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hx,hz,hxz]
    ring
  have h₃ : (∑ j, u j*v j)=c-a*b := by
    simp only [e₃,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hx,hxy,hxz,hyz]
    ring
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [h₁,h₂,h₃] at hh
  change 0 ≤ 1+2*a*b*c-a^2-b^2-c^2
  nlinarith only [hh]

private theorem Qpos : 0 < (Q : ℝ) := by norm_num [Q, Sphere4D7Core.Q]

private theorem normalized_close {u : ℤ} {x : ℝ}
    (h : |(u : ℝ)-(Q:ℝ)*x| ≤ 2) : |(u : ℝ)/(Q:ℝ)-x| ≤ 2/(Q:ℝ) := by
  rw [div_sub' Qpos.ne',abs_div,abs_of_pos Qpos]
  exact div_le_div_of_nonneg_right h Qpos.le

private theorem triple_error {a b c x y z δ : ℝ} (δ0 : 0 ≤ δ)
    (hx : |x|≤1) (hy : |y|≤1) (hb : |b|≤2) (hc : |c|≤2)
    (da : |a-x|≤δ) (db : |b-y|≤δ) (dc : |c-z|≤δ) :
    |a*b*c-x*y*z| ≤ 7*δ := by
  rw [show a*b*c-x*y*z = (a-x)*(b*c)+x*(b-y)*c+(x*y)*(c-z) by ring]
  calc
    _ ≤ |(a-x)*(b*c)|+|x*(b-y)*c|+|(x*y)*(c-z)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ δ*(2*2)+1*δ*2+(1*1)*δ := by
      simp only [abs_mul]
      gcongr
    _ = _ := by ring

theorem rounded_gram_d4 (U V Z : ℕ → ℤ) (x y z : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hu : ∀ i ≤ 2, |(U i : ℝ)-(Q:ℝ)*x^i| ≤ 2)
    (hv : ∀ i ≤ 2, |(V i : ℝ)-(Q:ℝ)*y^i| ≤ 2)
    (hw : ∀ i ≤ 2, |(Z i : ℝ)-(Q:ℝ)*z^i| ≤ 2)
    (hG : -(42/5:ℝ)/144 ≤ 1+2*x*y*z-x^2-y^2-z^2) :
    0 ≤ 305*Q^3 + 576*U 1*V 1*Z 1 - 288*Q^2*(U 2 + V 2 + Z 2) := by
  let u := (U 1 : ℝ)/(Q:ℝ)
  let v := (V 1 : ℝ)/(Q:ℝ)
  let w := (Z 1 : ℝ)/(Q:ℝ)
  have h₁ : |u-x|≤2/(Q:ℝ) := by simpa only [u,pow_one] using normalized_close (hu 1 (by decide))
  have h₂ : |v-y|≤2/(Q:ℝ) := by simpa only [v,pow_one] using normalized_close (hv 1 (by decide))
  have h₃ : |w-z|≤2/(Q:ℝ) := by simpa only [w,pow_one] using normalized_close (hw 1 (by decide))
  have cap (a b : ℝ) (hb : |b| ≤ 1) (hab : |a-b|≤2/(Q:ℝ)) : |a|≤2 := by
    have he : |a|≤|a-b|+|b| := by
      simpa only [sub_add_cancel] using abs_add_le (a-b) b
    have hl : (2:ℝ)/(Q:ℝ) ≤ 1 := by norm_num [Q, Sphere4D7Core.Q]
    linarith only [he,hab,hb,hl]
  have err := triple_error (show 0 ≤ (2:ℝ)/(Q:ℝ) by exact div_nonneg (by norm_num) Qpos.le)
    hx hy (cap v y hy h₂) (cap w z hz h₃) h₁ h₂ h₃
  have ex := (abs_le.mp (normalized_close (hu 2 (by decide)))).2
  have ey := (abs_le.mp (normalized_close (hv 2 (by decide)))).2
  have ez := (abs_le.mp (normalized_close (hw 2 (by decide)))).2
  have eprod := (abs_le.mp err).1
  have hh : (0:ℝ) ≤ 305/288 + 2*u*v*w -
      ((U 2 : ℝ)/(Q:ℝ)+(V 2 : ℝ)/(Q:ℝ)+(Z 2 : ℝ)/(Q:ℝ)) := by
    have hsmall : (34:ℝ)/(Q:ℝ)<1/1440 := by
      norm_num [Q,Sphere4D7Core.Q]
    simp only [div_eq_mul_inv] at hsmall eprod ex ey ez ⊢
    linarith only [hsmall,hG,eprod,ex,ey,ez]
  have hm := mul_nonneg (show 0 ≤ 288*(Q:ℝ)^3 by exact mul_nonneg (by norm_num) (pow_nonneg Qpos.le _)) hh
  have hcast : (0 : ℝ) ≤ 305*(Q:ℝ)^3 + 576*(U 1 : ℝ)*(V 1 : ℝ)*(Z 1 : ℝ)
      - 288*(Q:ℝ)^2*((U 2 : ℝ)+(V 2 : ℝ)+(Z 2 : ℝ)) := by
    have heq : 288*(Q:ℝ)^3*(305/288 + 2*u*v*w -
        ((U 2 : ℝ)/(Q:ℝ)+(V 2 : ℝ)/(Q:ℝ)+(Z 2 : ℝ)/(Q:ℝ))) =
        305*(Q:ℝ)^3 + 576*(U 1 : ℝ)*(V 1 : ℝ)*(Z 1 : ℝ)
        - 288*(Q:ℝ)^2*((U 2 : ℝ)+(V 2 : ℝ)+(Z 2 : ℝ)) := by
      dsimp only [u,v,w]
      field_simp [Qpos.ne'] <;> ring
    rw [← heq]
    exact hm
  exact_mod_cast hcast

theorem guard_d4 (u v : Bool) (U V Z : ℕ → ℤ) (x y z : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (hu : ∀ i ≤ 2, |(U i : ℝ)-(Q:ℝ)*x^i| ≤ 2)
    (hv : ∀ i ≤ 2, |(V i : ℝ)-(Q:ℝ)*y^i| ≤ 2)
    (hw : ∀ i ≤ 2, |(Z i : ℝ)-(Q:ℝ)*z^i| ≤ 2)
    (hG : -(42/5:ℝ)/144 ≤ 1+2*x*y*z-x^2-y^2-z^2) :
    0 ≤ Sphere4SmallPacked.guard false u v U V Z := by
  cases u <;> cases v <;> simp [Sphere4SmallPacked.guard,guarded]
  exact sub_nonneg.mp (rounded_gram_d4 U V Z x y z hx hy hz hu hv hw hG)

end Sphere4SmallGram
end

-- Sphere4LowDiff
section
namespace Sphere4LowDiff

def dm (e : Bool) : ℝ := if e then 5 else 4
noncomputable def alph (e : Bool) : ℝ := 4*(dm e+2)/dm e
noncomputable def x0 (e : Bool) : ℝ := if e then 67/100 else 4/5
noncomputable def x1 (e : Bool) : ℝ := if e then 4/25 else 3/10
noncomputable def x2 (e : Bool) : ℝ := if e then 13/50 else 3/5
noncomputable def ρ (e : Bool) : ℝ := if e then 1/10 else 1/2
noncomputable def plow (e : Bool) : ℝ := if e then 77/50 else 1
noncomputable def phigh (e : Bool) : ℝ := if e then 369/100 else 19/5
noncomputable def qlow (e : Bool) : ℝ := if e then 14/5 else 13/5

noncomputable def rad (e : Bool) (x : ℝ) : ℝ := dm e+3-alph e*Real.cos x
noncomputable def g (e : Bool) (s x : ℝ) : ℝ := (s*Real.sqrt (rad e x)-1)/(dm e+2)
noncomputable def g₁ (e : Bool) (s x : ℝ) : ℝ :=
  s*alph e*Real.sin x/(2*(dm e+2)*Real.sqrt (rad e x))
noncomputable def g₂ (e : Bool) (s x : ℝ) : ℝ :=
  s*alph e*Real.cos x/(2*(dm e+2)*Real.sqrt (rad e x)) -
    s*(alph e)^2*(Real.sin x)^2/(4*(dm e+2)*(Real.sqrt (rad e x))^3)

theorem alph_pos (e : Bool) : 0< alph e := by cases e <;> norm_num [alph,dm]
theorem denom_pos (e : Bool) : 0< dm e+2 := by cases e <;> norm_num [dm]
theorem rad_lower (e : Bool) (x : ℝ) : (plow e)^2 ≤ rad e x := by
  have h := Real.cos_le_one x
  cases e <;> norm_num [plow,rad,dm,alph] <;> linarith only [h]
theorem rad_upper (e : Bool) (x : ℝ) : rad e x ≤ (phigh e)^2 := by
  have h := Real.neg_one_le_cos x
  cases e <;> norm_num [phigh,rad,dm,alph] <;> linarith only [h]
theorem rad_pos (e : Bool) (x : ℝ) : 0< rad e x := by
  apply lt_of_lt_of_le _ (rad_lower e x)
  cases e <;> norm_num [plow]
theorem sq_root (e : Bool) (x : ℝ) : (Real.sqrt (rad e x))^2=rad e x :=
  Real.sq_sqrt (rad_pos e x).le
theorem root_bounds (e : Bool) (x : ℝ) : plow e≤ Real.sqrt (rad e x) ∧
    Real.sqrt (rad e x)≤ phigh e := by
  have h1 : 0≤ plow e := by cases e <;> norm_num [plow]
  have h2 : 0≤ phigh e := by cases e <;> norm_num [phigh]
  constructor
  · apply (sq_le_sq₀ h1 (Real.sqrt_nonneg _)).mp
    rw [sq_root]
    exact rad_lower e x
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) h2).mp
    rw [sq_root]
    exact rad_upper e x
theorem rad_deriv (e : Bool) (x : ℝ) :
    HasDerivAt (rad e) (alph e*Real.sin x) x := by
  have h := (hasDerivAt_const x (dm e+3)).sub ((Real.hasDerivAt_cos x).const_mul (alph e))
  have he : (0:ℝ)-alph e*(-Real.sin x)=alph e*Real.sin x := by ring
  rw [he] at h
  exact h
theorem root_deriv (e : Bool) (x : ℝ) :
    HasDerivAt (fun y => Real.sqrt (rad e y)) (alph e*Real.sin x/(2*Real.sqrt (rad e x))) x :=
  (rad_deriv e x).sqrt (rad_pos e x).ne'
theorem g_deriv (e : Bool) (s x : ℝ) : HasDerivAt (g e s) (g₁ e s x) x := by
  have h := (((root_deriv e x).const_mul s).sub_const 1).div_const (dm e+2)
  change HasDerivAt (g e s) _ x at h
  suffices he : g₁ e s x = s*(alph e*Real.sin x/(2*Real.sqrt (rad e x)))/(dm e+2) by
    rw [he]
    exact h
  unfold g₁
  field_simp [(denom_pos e).ne',(Real.sqrt_pos.2 (rad_pos e x)).ne']
theorem g₁_deriv (e : Bool) (s x : ℝ) : HasDerivAt (g₁ e s) (g₂ e s x) x := by
  have hp := Real.sqrt_pos.2 (rad_pos e x)
  have hd := denom_pos e
  have hne : 2*(dm e+2)*Real.sqrt (rad e x) ≠ 0 := by positivity
  have h := ((Real.hasDerivAt_sin x).const_mul (s*alph e)).div
    ((root_deriv e x).const_mul (2*(dm e+2))) hne
  change HasDerivAt (g₁ e s) _ x at h
  suffices he : g₂ e s x =
      (s*alph e*Real.cos x*(2*(dm e+2)*Real.sqrt (rad e x)) -
      s*alph e*Real.sin x*(2*(dm e+2)*(alph e*Real.sin x/(2*Real.sqrt (rad e x))))) /
      (2*(dm e+2)*Real.sqrt (rad e x))^2 by
    rw [he]
    exact h
  unfold g₂
  field_simp [hp.ne',hd.ne']
  ring
theorem abs_g (e : Bool) (s x : ℝ) (hs : |s|=1) : |g e s x|≤ x0 e := by
  unfold g
  rw [abs_div,abs_of_nonneg (denom_pos e).le]
  apply (div_le_iff₀ (denom_pos e)).2
  have h := abs_sub (s*Real.sqrt (rad e x)) 1
  rw [abs_mul,hs,one_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_one] at h
  have H := (root_bounds e x).2
  cases e <;> norm_num [x0,dm,phigh] at * <;> linarith only [h,H]
theorem abs_g₁ (e : Bool) (s x : ℝ) (hs : |s|=1) : |g₁ e s x|≤ x1 e := by
  have hp := Real.sqrt_pos.2 (rad_pos e x)
  have hd := denom_pos e
  have ha := alph_pos e
  have hpos : 0<2*(dm e+2)*Real.sqrt (rad e x) := by positivity
  have hy : 0≤ x1 e := by cases e <;> norm_num [x1]
  unfold g₁
  rw [abs_div,abs_mul,abs_mul,hs,one_mul,abs_of_nonneg ha.le,abs_of_nonneg hpos.le]
  apply (div_le_iff₀ hpos).2
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,mul_pow,sq_abs,sq_root]
  have hh := Real.sin_sq_add_cos_sq x
  cases e
  · have hc := sq_nonneg (6*Real.cos x-(162/25:ℝ))
    norm_num [x1,alph,dm,rad]
    nlinarith only [hh,hc]
  · have hc := sq_nonneg ((28/5:ℝ)*Real.cos x-(1568/625:ℝ))
    norm_num [x1,alph,dm,rad]
    nlinarith only [hh,hc]

theorem abs_g₂ (e : Bool) (s x : ℝ) (hs : |s|=1) : |g₂ e s x|≤ x2 e := by
  let Q := Real.sqrt (rad e x)
  let D := dm e+2
  let a := alph e
  let A := a*Real.cos x/(2*D*Q)
  let B := a^2*(Real.sin x)^2/(4*D*Q^3)
  have hq : 0< Q := Real.sqrt_pos.2 (rad_pos e x)
  have hd : 0< D := denom_pos e
  have ha : 0< a := alph_pos e
  have H : g₂ e s x=s*(A-B) := by dsimp [g₂,A,B,Q,D,a]; ring
  rw [H,abs_mul,hs,one_mul]
  have hb : 0≤ B := by dsimp [B]; positivity
  have hS : (Real.sin x)^2≤1 := by
    nlinarith only [Real.sin_sq_add_cos_sq x,sq_nonneg (Real.cos x)]
  have hA (z : ℝ) (hz : 0< z) (hQ : z≤ Q) : |A|≤ a/(2*D*z) := by
    have hc := Real.abs_cos_le_one x
    rw [show |A|=a*|Real.cos x|/(2*D*Q) by
      unfold A; rw [abs_div,abs_mul,abs_of_nonneg ha.le,abs_of_nonneg (by positivity : 0≤2*D*Q)]]
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · nlinarith only [mul_le_mul_of_nonneg_left hc ha.le]
    · exact mul_le_mul_of_nonneg_left hQ (by positivity)
  have hB (z : ℝ) (hz : 0< z) (hQ : z≤ Q) : B≤ a^2/(4*D*z^3) := by
    unfold B
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · nlinarith only [mul_le_mul_of_nonneg_left hS (sq_nonneg a)]
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hQ 3) (by positivity)
  by_cases hcos : 0≤ Real.cos x
  · have hA0 : 0≤ A := by dsimp [A]; positivity
    have hL : 0< plow e := by cases e <;> norm_num [plow]
    have hLQ := (root_bounds e x).1
    have hAu := hA _ hL hLQ
    rw [abs_of_nonneg hA0] at hAu
    have hs2 : (Real.sin x)^2≤2*(1-Real.cos x) := by
      nlinarith only [Real.sin_sq_add_cos_sq x,sq_nonneg (1-Real.cos x)]
    have hmul := mul_le_mul_of_nonneg_left hs2 ha.le
    have h2 : a*(Real.sin x)^2≤2*Q^2 := by
      change a*(Real.sin x)^2 ≤ 2*(Real.sqrt (rad e x))^2
      rw [sq_root]
      have hN : a≤ dm e+3 := by cases e <;> norm_num [a,alph,dm]
      unfold rad
      change a*(Real.sin x)^2≤2*(dm e+3-a*Real.cos x)
      nlinarith only [hmul,hN]
    have hratio : a*(Real.sin x)^2/(2*Q^2) ≤ 1 :=
      (div_le_iff₀ (by positivity)).2 (by linarith only [h2])
    have hBq : B≤ a/(2*D*Q) := by
      have hEq : B=(a/(2*D*Q))*(a*(Real.sin x)^2/(2*Q^2)) := by
        unfold B
        field_simp [hd.ne',hq.ne']
        ring
      rw [hEq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio (by positivity : 0≤ a/(2*D*Q))
    have hBup : B≤ a/(2*D*plow e) := hBq.trans
      (div_le_div₀ (le_of_lt ha) le_rfl (by positivity) (mul_le_mul_of_nonneg_left hLQ (by positivity)))
    have hc : a/(2*D*plow e)≤ x2 e := by cases e <;> norm_num [a,D,alph,dm,plow,x2]
    exact abs_le.mpr ⟨by linarith only [hBup,hA0,hc],by linarith only [hAu,hb,hc]⟩
  · have hL : 0< qlow e := by cases e <;> norm_num [qlow]
    have hLQ : qlow e≤ Q := by
      apply (sq_le_sq₀ hL.le hq.le).mp
      change (qlow e)^2 ≤ (Real.sqrt (rad e x))^2
      rw [sq_root]
      have hc := le_of_not_ge hcos
      cases e <;> norm_num [qlow,rad,dm,alph] <;> linarith only [hc]
    have haB := hA _ hL hLQ
    have hbB := hB _ hL hLQ
    have hc : a/(2*D*qlow e)+a^2/(4*D*(qlow e)^3)≤ x2 e := by
      cases e <;> norm_num [a,D,alph,dm,qlow,x2]
    have hh := abs_sub A B
    rw [abs_of_nonneg hb] at hh
    linarith only [haB,hbB,hc,hh]

theorem lip_g (e : Bool) (s x y : ℝ) (hs : |s|=1) :
    |g e s x-g e s y|≤ x1 e*|x-y| := by
  have A : Monotone (fun t : ℝ => x1 e*t+g e s t) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun t => x1 e+g₁ e s t)
    · intro t
      have h := ((hasDerivAt_id t).const_mul (x1 e)).add (g_deriv e s t)
      rw [mul_one] at h
      exact h
    · intro t
      change 0≤ x1 e+g₁ e s t
      linarith only [(abs_le.mp (abs_g₁ e s t hs)).1]
  have B : Monotone (fun t : ℝ => x1 e*t-g e s t) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun t => x1 e-g₁ e s t)
    · intro t
      have h := ((hasDerivAt_id t).const_mul (x1 e)).sub (g_deriv e s t)
      rw [mul_one] at h
      exact h
    · intro t
      change 0≤ x1 e-g₁ e s t
      exact sub_nonneg.mpr (abs_le.mp (abs_g₁ e s t hs)).2
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact abs_le.mpr ⟨by have hh := B h; dsimp at hh; linarith only [hh],
      by have hh := A h; dsimp at hh; linarith only [hh]⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact abs_le.mpr ⟨by have hh := A h; dsimp at hh; linarith only [hh],
      by have hh := B h; dsimp at hh; linarith only [hh]⟩

noncomputable def gramDet (a b c : ℝ) : ℝ := 1+2*a*b*c-a^2-b^2-c^2

theorem gram_lip (a b c A B C : ℝ)
    (ha : |a|≤4/5) (hb : |b|≤4/5) (hc : |c|≤4/5)
    (hA : |A|≤4/5) (hB : |B|≤4/5) (hC : |C|≤4/5) :
    |gramDet A B C-gramDet a b c| ≤ (72/25)*(|A-a| +|B-b| +|C-c|) := by
  have hco (x y z w : ℝ) (hx : |x|≤4/5) (hy : |y|≤4/5) (hz : |z|≤4/5)
      (hw : |w|≤4/5) : |2*x*y-(z+w)| ≤ (72/25:ℝ) := by
    apply (abs_sub _ _).trans
    apply (add_le_add le_rfl (abs_add_le _ _)).trans
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    calc
      _ ≤ (2:ℝ)*(4/5)*(4/5)+(4/5+4/5) := by gcongr
      _ = _ := by norm_num
  have he : gramDet A B C-gramDet a b c =
    (A-a)*(2*B*C-(A+a))+(B-b)*(2*a*C-(B+b))+(C-c)*(2*a*b-(C+c)) := by
    unfold gramDet; ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  simp only [abs_mul]
  calc
    _ ≤ |A-a| *(72/25)+|B-b| *(72/25)+|C-c| *(72/25) := by
      have h₁ := hco B C A a hB hC hA ha
      have h₂ := hco a C B b ha hC hB hb
      have h₃ := hco a b C c ha hb hC hc
      gcongr
    _ = _ := by ring

theorem gram_grid_d4 (s u v x y z X Y Z : ℝ)
    (hs : |s|=1) (hu : |u|=1) (hv : |v|=1)
    (hx : |X-x|≤ Real.pi/144) (hy : |Y-y|≤ Real.pi/144) (hz : |Z-z|≤ Real.pi/144)
    (hG : 0≤ gramDet (g false s x) (g false u y) (g false v z)) :
    -(42/5)/144≤ gramDet (g false s X) (g false u Y) (g false v Z) := by
  have h₁ : |g false s X-g false s x|≤(3/10)*(Real.pi/144) :=
    (lip_g false s X x hs).trans (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ)≤3/10))
  have h₂ : |g false u Y-g false u y|≤(3/10)*(Real.pi/144) :=
    (lip_g false u Y y hu).trans (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ)≤3/10))
  have h₃ : |g false v Z-g false v z|≤(3/10)*(Real.pi/144) :=
    (lip_g false v Z z hv).trans (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ)≤3/10))
  have h := gram_lip _ _ _ _ _ _
    (abs_g false s x hs) (abs_g false u y hu) (abs_g false v z hv)
    (abs_g false s X hs) (abs_g false u Y hu) (abs_g false v Z hv)
  have hbound : |gramDet (g false s X) (g false u Y) (g false v Z)-
      gramDet (g false s x) (g false u y) (g false v z)|≤(42/5)/144 := by
    linarith only [h,h₁,h₂,h₃,Real.pi_lt_d4]
  linarith only [(abs_le.mp hbound).1,hG]

end Sphere4LowDiff
end

-- Sphere4LowInterp
section
open scoped BigOperators
namespace Sphere4LowInterp

open Sphere4LowDiff Sphere4Small16
open Sphere4D7Interp (sg abs_sg)
open Sphere4D7Diff (seg seg_deriv taylor01)
variable (five : Bool)

private theorem x0_nonneg : 0≤ x0 five := by cases five <;> norm_num [x0]
private theorem x1_nonneg : 0≤ x1 five := by cases five <;> norm_num [x1]
private theorem x2_nonneg : 0≤ x2 five := by cases five <;> norm_num [x2]

noncomputable def fP (s : ℝ) (i : ℕ) (x : ℝ) : ℝ := (g five s x)^i
noncomputable def fP₁ (s : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  (i:ℝ)*(g five s x)^(i-1)*g₁ five s x
noncomputable def fP₂ (s : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  (i:ℝ)*(g five s x)^(i-1)*g₂ five s x +
    (i:ℝ)*((i-1:ℕ):ℝ)*(g five s x)^(i-2)*(g₁ five s x)^2

theorem fP_deriv (s : ℝ) (i : ℕ) (x : ℝ) :
    HasDerivAt (fP five s i) (fP₁ five s i x) x := by
  exact (g_deriv five s x).pow i

theorem fP₁_deriv (s : ℝ) (i : ℕ) (x : ℝ) :
    HasDerivAt (fP₁ five s i) (fP₂ five s i x) x := by
  have h := ((((g_deriv five s x).pow (i-1)).const_mul (i:ℝ)).mul (g₁_deriv five s x))
  change HasDerivAt (fP₁ five s i) _ x at h
  suffices he : fP₂ five s i x =
      (i:ℝ)*(((i-1:ℕ):ℝ)*g five s x^(i-1-1)*g₁ five s x)*g₁ five s x +
      (i:ℝ)*g five s x^(i-1)*g₂ five s x by rw [he]; exact h
  unfold fP₂
  rw [show i-1-1=i-2 by omega]
  ring

noncomputable def radi (i : ℕ) : ℝ :=
  (i:ℝ)*(x2 five)*(x0 five)^(i-1) +
    (i:ℝ)*((i-1:ℕ):ℝ)*(x1 five)^2*(x0 five)^(i-2)

theorem abs_fP (s : ℝ) (hs : |s|=1) (i : ℕ) (x : ℝ) :
    |fP five s i x| ≤ (x0 five)^i := by
  rw [fP,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_g five s x hs) _

theorem abs_fP₁ (s : ℝ) (hs : |s|=1) (i : ℕ) (x : ℝ) :
    |fP₁ five s i x| ≤ (i:ℝ)*(x0 five)^(i-1)*x1 five := by
  unfold fP₁
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg i), abs_pow]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_g five s x hs) (i-1)
  have h₂ := abs_g₁ five s x hs
  have hx := x0_nonneg five
  gcongr

theorem abs_fP₂ (s : ℝ) (hs : |s|=1) (i : ℕ) (x : ℝ) :
    |fP₂ five s i x| ≤ radi five i := by
  unfold fP₂ radi
  apply (abs_add_le _ _).trans
  simp only [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (i-1))]
  rw [show ((i:ℝ)*(x2 five)*(x0 five)^(i-1) +
        (i:ℝ)*((i-1:ℕ):ℝ)*(x1 five)^2*(x0 five)^(i-2)) =
      (i:ℝ)*(x0 five)^(i-1)*(x2 five) +
        (i:ℝ)*((i-1:ℕ):ℝ)*(x0 five)^(i-2)*(x1 five)^2 by ring]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_g five s x hs) (i-1)
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (abs_g five s x hs) (i-2)
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) (abs_g₁ five s x hs) 2
  have h₄ := abs_g₂ five s x hs
  have hx := x0_nonneg five
  gcongr

noncomputable def budget (i j : ℕ) : ℝ :=
  radi five i*(x0 five)^j + radi five j*(x0 five)^i +
    2*(i:ℝ)*(j:ℝ)*(x1 five)^2*(x0 five)^(i+j-2)

noncomputable def mon (s u : ℝ) (i j : ℕ) (a b c d t : ℝ) : ℝ :=
  fP five s i (seg a b t) * fP five u j (seg c d t)
noncomputable def mon₁ (s u : ℝ) (i j : ℕ) (a b c d t : ℝ) : ℝ :=
  b*fP₁ five s i (seg a b t)*fP five u j (seg c d t) +
  d*fP five s i (seg a b t)*fP₁ five u j (seg c d t)
noncomputable def mon₂ (s u : ℝ) (i j : ℕ) (a b c d t : ℝ) : ℝ :=
  b^2*fP₂ five s i (seg a b t)*fP five u j (seg c d t) +
  d^2*fP five s i (seg a b t)*fP₂ five u j (seg c d t) +
  2*b*d*fP₁ five s i (seg a b t)*fP₁ five u j (seg c d t)

theorem mon_deriv (s u : ℝ) (i j : ℕ) (a b c d t : ℝ) :
    HasDerivAt (mon five s u i j a b c d) (mon₁ five s u i j a b c d t) t := by
  have h := ((fP_deriv five s i (seg a b t)).comp t (seg_deriv a b t)).mul
    ((fP_deriv five u j (seg c d t)).comp t (seg_deriv c d t))
  change HasDerivAt (mon five s u i j a b c d) _ t at h
  suffices he : mon₁ five s u i j a b c d t =
      fP₁ five s i (seg a b t)*b*fP five u j (seg c d t) +
      fP five s i (seg a b t)*(fP₁ five u j (seg c d t)*d) by rw [he]; exact h
  unfold mon₁
  ring

theorem mon₁_deriv (s u : ℝ) (i j : ℕ) (a b c d t : ℝ) :
    HasDerivAt (mon₁ five s u i j a b c d) (mon₂ five s u i j a b c d t) t := by
  have h₁ := (fP₁_deriv five s i (seg a b t)).comp t (seg_deriv a b t)
  have h₂ := (fP_deriv five u j (seg c d t)).comp t (seg_deriv c d t)
  have h₃ := (fP_deriv five s i (seg a b t)).comp t (seg_deriv a b t)
  have h₄ := (fP₁_deriv five u j (seg c d t)).comp t (seg_deriv c d t)
  have h := ((h₁.const_mul b).mul h₂).add ((h₃.const_mul d).mul h₄)
  change HasDerivAt (mon₁ five s u i j a b c d) _ t at h
  suffices he : mon₂ five s u i j a b c d t =
      (b*(fP₂ five s i (seg a b t)*b)*fP five u j (seg c d t) +
        b*fP₁ five s i (seg a b t)*(fP₁ five u j (seg c d t)*d)) +
      (d*(fP₁ five s i (seg a b t)*b)*fP₁ five u j (seg c d t) +
        d*fP five s i (seg a b t)*(fP₂ five u j (seg c d t)*d)) by rw [he]; exact h
  unfold mon₂
  ring

theorem cross_budget (i j : ℕ) :
    ((i:ℝ)*(x0 five)^(i-1)*x1 five) * ((j:ℝ)*(x0 five)^(j-1)*x1 five) =
      (i:ℝ)*(j:ℝ)*(x1 five)^2*(x0 five)^(i+j-2) := by
  cases i with
  | zero => simp
  | succ i =>
    cases j with
    | zero => simp
    | succ j =>
      have he : (i+1)+(j+1)-2 = i+j := by omega
      rw [he,pow_add,Nat.succ_sub_one,Nat.succ_sub_one]
      ring

noncomputable def crossC (i j : ℕ) : ℝ :=
  (i:ℝ)*(j:ℝ)*(x1 five)^2*(x0 five)^(i+j-2)
noncomputable def leftC (i j : ℕ) : ℝ := radi five i*(x0 five)^j + crossC five i j
noncomputable def rightC (i j : ℕ) : ℝ := radi five j*(x0 five)^i + crossC five i j

theorem abs_mon₂_aniso (s u : ℝ) (hs : |s|=1) (hu : |u|=1) (i j : ℕ)
    (a b c d t : ℝ) :
    |mon₂ five s u i j a b c d t| ≤ b^2*leftC five i j + d^2*rightC five i j := by
  let x := seg a b t
  let y := seg c d t
  change |b^2*fP₂ five s i x*fP five u j y + d^2*fP five s i x*fP₂ five u j y +
    2*b*d*fP₁ five s i x*fP₁ five u j y| ≤ _
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ)≤2), sq_abs]
  have hbd : 2*|b| *|d| ≤ b^2+d^2 := by
    nlinarith only [sq_nonneg (|b| -|d|),sq_abs b,sq_abs d]
  calc
    _ ≤ b^2*radi five i*(x0 five)^j + d^2*(x0 five)^i*radi five j +
        (b^2+d^2)*(((i:ℝ)*(x0 five)^(i-1)*x1 five)*((j:ℝ)*(x0 five)^(j-1)*x1 five)) := by
      have hx := abs_fP five s hs i x
      have hy := abs_fP five u hu j y
      have hx₁ := abs_fP₁ five s hs i x
      have hy₁ := abs_fP₁ five u hu j y
      have hx₂ := abs_fP₂ five s hs i x
      have hy₂ := abs_fP₂ five u hu j y
      calc
        _ ≤ b^2*radi five i*(x0 five)^j + d^2*(x0 five)^i*radi five j +
            (b^2+d^2)*((i:ℝ)*(x0 five)^(i-1)*x1 five)*((j:ℝ)*(x0 five)^(j-1)*x1 five) := by
              have h0 := x0_nonneg five
              have h1 := x1_nonneg five
              have h2 := x2_nonneg five
              gcongr <;> (try unfold radi) <;> positivity
        _ = _ := by ring
    _ = _ := by unfold leftC rightC crossC; rw [cross_budget]; ring

theorem mon_remainder (s u : ℝ) (hs : |s|=1) (hu : |u|=1) (i j : ℕ)
    (a b c d : ℝ) :
    |mon five s u i j a b c d 1 - mon five s u i j a b c d 0 -
      mon₁ five s u i j a b c d 0| ≤ (b^2*leftC five i j+d^2*rightC five i j)/2 :=
  taylor01 (mon_deriv five s u i j a b c d) (mon₁_deriv five s u i j a b c d)
    (abs_mon₂_aniso five s u hs hu i j a b c d)

noncomputable def m₀ (i j : ℕ) : ℝ := Sphere4Angles.moment (N five) (D five) 0 i j
noncomputable def m₁ : ℕ → ℕ → ℝ
  | 1,1 => N five / D five
  | 1,3 | 3,1 => 3*(N five/(D five*(D five+2)))
  | _,_ => 0
noncomputable def m₂ : ℕ → ℕ → ℝ
  | 2,2 => 2*(N five/(D five*(D five+2)))
  | _,_ => 0

theorem moment_split (z : ℝ) (k : Fin 14) :
    Sphere4Angles.moment (N five) (D five) z (P k).1 (P k).2 =
      m₀ five (P k).1 (P k).2 + m₁ five (P k).1 (P k).2*z + m₂ five (P k).1 (P k).2*z^2 := by
  fin_cases k <;> norm_num [P,Sphere4Angles.moment,m₀,m₁,m₂] <;> ring

noncomputable def target (s : ℝ) (i j : ℕ) (x : ℝ) : ℝ :=
  (m₀ five i j + m₁ five i j*fP five s 1 x + m₂ five i j*fP five s 2 x-
    fP five s i x-fP five s j x)/(n five : ℝ)
noncomputable def target₁ (s : ℝ) (i j : ℕ) (x : ℝ) : ℝ :=
  (m₁ five i j*fP₁ five s 1 x+m₂ five i j*fP₁ five s 2 x-
    fP₁ five s i x-fP₁ five s j x)/(n five : ℝ)
noncomputable def target₂ (s : ℝ) (i j : ℕ) (x : ℝ) : ℝ :=
  (m₁ five i j*fP₂ five s 1 x+m₂ five i j*fP₂ five s 2 x-
    fP₂ five s i x-fP₂ five s j x)/(n five : ℝ)

theorem target_deriv (s : ℝ) (i j : ℕ) (x : ℝ) :
    HasDerivAt (target five s i j) (target₁ five s i j x) x := by
  have h := ((((((fP_deriv five s 1 x).const_mul (m₁ five i j)).const_add (m₀ five i j)).add
    ((fP_deriv five s 2 x).const_mul (m₂ five i j))).sub (fP_deriv five s i x)).sub
      (fP_deriv five s j x)).div_const (n five : ℝ)
  exact h

theorem target₁_deriv (s : ℝ) (i j : ℕ) (x : ℝ) :
    HasDerivAt (target₁ five s i j) (target₂ five s i j x) x := by
  have h := (((((fP₁_deriv five s 1 x).const_mul (m₁ five i j)).add
    ((fP₁_deriv five s 2 x).const_mul (m₂ five i j))).sub (fP₁_deriv five s i x)).sub
      (fP₁_deriv five s j x)).div_const (n five : ℝ)
  exact h

theorem abs_target₂ (s : ℝ) (hs : |s|=1) (k : Fin 14) (x : ℝ) :
    |target₂ five s (P k).1 (P k).2 x| ≤ ρ five := by
  let i := (P k).1
  let j := (P k).2
  change |target₂ five s i j x| ≤ _
  have hn : (0:ℝ)<(n five:ℝ) := by cases five <;> norm_num [n]
  unfold target₂
  rw [abs_div,abs_of_nonneg hn.le]
  apply (div_le_iff₀ hn).2
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  apply (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans
  simp only [abs_mul]
  calc
    _ ≤ |m₁ five i j| * radi five 1+|m₂ five i j| * radi five 2+radi five i+radi five j := by
      have h₁ := abs_fP₂ five s hs 1 x
      have h₂ := abs_fP₂ five s hs 2 x
      have hi := abs_fP₂ five s hs i x
      have hj := abs_fP₂ five s hs j x
      gcongr
    _ ≤ _ := by
      dsimp [i,j]
      fin_cases k <;> cases five <;> norm_num [P,m₁,m₂,radi,ρ,n,N,D,x0,x1,x2]

theorem target_remainder (s : ℝ) (hs : |s|=1) (k : Fin 14) (a b : ℝ) :
    |target five s (P k).1 (P k).2 (seg a b 1)-
      target five s (P k).1 (P k).2 (seg a b 0)-
      b*target₁ five s (P k).1 (P k).2 (seg a b 0)| ≤ (b^2*ρ five)/2 := by
  let i := (P k).1
  let j := (P k).2
  apply taylor01 (f:=fun t => target five s i j (seg a b t))
    (D:=fun t => b*target₁ five s i j (seg a b t))
    (E:=fun t => b^2*target₂ five s i j (seg a b t))
  · intro t
    have ht := (target_deriv five s i j (seg a b t)).comp t (seg_deriv a b t)
    rw [mul_comm] at ht
    exact ht
  · intro t
    have ht := ((target₁_deriv five s i j (seg a b t)).comp t (seg_deriv a b t)).const_mul b
    change HasDerivAt (fun q => b*target₁ five s i j (seg a b q)) _ t at ht
    suffices he : b^2*target₂ five s i j (seg a b t)=b*(target₂ five s i j (seg a b t)*b) by
      rw [he]; exact ht
    ring
  · intro t
    rw [abs_mul,abs_of_nonneg (sq_nonneg b)]
    exact mul_le_mul_of_nonneg_left (abs_target₂ five s hs k _) (sq_nonneg b)

noncomputable def gram (s : Bool) (t : ℝ) : ℝ := g five (sg s) t
noncomputable def feat (s u v : ℝ) (k : Fin 14) (a b c d e f t : ℝ) : ℝ :=
  (2:ℝ)^((P k).1+(P k).2)*(mon five s u (P k).1 (P k).2 a b c d t -
    target five v (P k).1 (P k).2 (seg e f t))
noncomputable def featD (s u v : ℝ) (k : Fin 14) (a b c d e f t : ℝ) : ℝ :=
  (2:ℝ)^((P k).1+(P k).2)*(mon₁ five s u (P k).1 (P k).2 a b c d t -
    f*target₁ five v (P k).1 (P k).2 (seg e f t))

theorem feat_eq (s u v : Bool) (k : Fin 14) (a b c d e f t : ℝ) :
    feat five (sg s) (sg u) (sg v) k a b c d e f t =
      feature five (gram five s (seg a b t)) (gram five u (seg c d t)) (gram five v (seg e f t)) k := by
  simp only [feat,mon,gram,fP,feature,target]
  rw [moment_split five]
  simp only [pow_one]

theorem featD_linear (s u v : ℝ) (k : Fin 14) (a b c d e f : ℝ) :
    featD five s u v k a b c d e f 0 =
      b*((2:ℝ)^((P k).1+(P k).2)*fP₁ five s (P k).1 a*fP five u (P k).2 c)+
      d*((2:ℝ)^((P k).1+(P k).2)*fP five s (P k).1 a*fP₁ five u (P k).2 c)-
      f*((2:ℝ)^((P k).1+(P k).2)*target₁ five v (P k).1 (P k).2 e) := by
  simp only [featD,mon₁,seg,mul_zero,add_zero]
  ring

theorem feat_remainder (s u v : ℝ) (hs : |s|=1) (hu : |u|=1) (hv : |v|=1)
    (k : Fin 14) (a b c d e f : ℝ) :
    |feat five s u v k a b c d e f 1-feat five s u v k a b c d e f 0-
      featD five s u v k a b c d e f 0| ≤
    (2:ℝ)^((P k).1+(P k).2)*(b^2*leftC five (P k).1 (P k).2+
      d^2*rightC five (P k).1 (P k).2+f^2*ρ five)/2 := by
  let i := (P k).1
  let j := (P k).2
  let M := mon five s u i j a b c d 1-mon five s u i j a b c d 0-mon₁ five s u i j a b c d 0
  let T := target five v i j (seg e f 1)-target five v i j (seg e f 0)-
    f*target₁ five v i j (seg e f 0)
  have he : feat five s u v k a b c d e f 1-feat five s u v k a b c d e f 0-
      featD five s u v k a b c d e f 0 = (2:ℝ)^(i+j)*(M-T) := by
    dsimp [feat,featD,i,j,M,T]; ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤(2:ℝ)^(i+j)),mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hM : |M|≤(b^2*leftC five i j+d^2*rightC five i j)/2 :=
    mon_remainder five s u hs hu i j a b c d
  have hT : |T|≤(f^2*ρ five)/2 := target_remainder five v hv k e f
  linarith only [hM,hT,abs_sub M T]

noncomputable def width : ℝ := Real.pi/(if five then 90 else 144)

def allowOrd (p : ℕ) : ℤ :=
  if five then
    match p with
    | 1 => 110223223
    | 2 => 305928902
    | 3 => 677321455
    | _ => 1348865285
  else
    match p with
    | 1 => 131559642
    | 2 => 392284951
    | 3 => 996976309
    | _ => 2315433099

theorem left_nonneg (i j : ℕ) : 0≤ leftC five i j := by
  cases five <;> unfold leftC crossC radi x0 x1 x2 <;> positivity
theorem right_nonneg (i j : ℕ) : 0≤ rightC five i j := by
  cases five <;> unfold rightC crossC radi x0 x1 x2 <;> positivity
theorem rho_nonneg : 0≤ρ five := by cases five <;> norm_num [ρ]

private theorem cap (k : Fin 14) :
    (width five)^2/8 * (2:ℝ)^((P k).1+(P k).2) *
      (leftC five (P k).1 (P k).2+rightC five (P k).1 (P k).2+ρ five) ≤
      ((allowOrd five ((P k).1+(P k).2):ℝ)-1000)/(Q:ℝ) := by
  have hp : Real.pi^2≤(3.1416:ℝ)^2 :=
    pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le _
  have hw : (width five)^2/8 ≤ (31:ℝ)/(25*(if five then 90 else 144)^2) := by
    unfold width
    rw [div_pow]
    cases five <;> norm_num <;> nlinarith only [hp]
  apply le_trans (b := ((31:ℝ)/(25*(if five then 90 else 144)^2))*
    (2:ℝ)^((P k).1+(P k).2)*(leftC five (P k).1 (P k).2+rightC five (P k).1 (P k).2+ρ five))
  · have ha := left_nonneg five (P k).1 (P k).2
    have hb := right_nonneg five (P k).1 (P k).2
    have hc := rho_nonneg five
    gcongr
  · fin_cases k <;> cases five <;> norm_num
      [P,leftC,rightC,crossC,radi,x0,x1,x2,ρ,allowOrd,Sphere4D7Error.Q]

variable {ι : Type*}

theorem weighted_feature (V : Finset ι) (w b d f : ι → ℝ)
    (hw : ∀ k ∈ V, 0≤ w k) (hSum : ∑ k ∈ V, w k = 1)
    (hb : ∑ k ∈ V, w k*b k = 0) (hd : ∑ k ∈ V, w k*d k = 0)
    (hf : ∑ k ∈ V, w k*f k = 0)
    (hb2 : ∑ k ∈ V, w k*(b k)^2 ≤ (width five)^2/4)
    (hd2 : ∑ k ∈ V, w k*(d k)^2 ≤ (width five)^2/4)
    (hf2 : ∑ k ∈ V, w k*(f k)^2 ≤ (width five)^2/4)
    (s u v : Bool) (x y z : ℝ) (j : Fin 14) :
    |(∑ k∈V, w k * feature five (gram five s (x+b k)) (gram five u (y+d k)) (gram five v (z+f k)) j) -
       feature five (gram five s x) (gram five u y) (gram five v z) j| ≤
        ((allowOrd five ((P j).1+(P j).2):ℝ)-1000)/(Q:ℝ) := by
  let i := (P j).1
  let l := (P j).2
  let F (k : ι) (t : ℝ) := feat five (sg s) (sg u) (sg v) j x (b k) y (d k) z (f k) t
  let D₀ (k : ι) := featD five (sg s) (sg u) (sg v) j x (b k) y (d k) z (f k) 0
  let R (k : ι) := F k 1-F k 0-D₀ k
  let A := feature five (gram five s x) (gram five u y) (gram five v z) j
  have hF0 (k : ι) : F k 0 = A := by
    simp only [F,A,feat_eq,seg,mul_zero,add_zero]
  have hF1 (k : ι) : F k 1 =
      feature five (gram five s (x+b k)) (gram five u (y+d k)) (gram five v (z+f k)) j := by
    simp only [F,feat_eq,seg,mul_one]
  have hD : ∑ k∈V, w k*D₀ k = 0 := by
    simp only [D₀,featD_linear,mul_sub,mul_add,←mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ←Finset.sum_mul,hb,hd,hf,zero_mul,add_zero,sub_zero]
  have he : (∑ k ∈ V,w k * F k 1)-A = ∑ k∈V,w k*R k := by
    simp only [R,mul_sub,Finset.sum_sub_distrib,hF0,←Finset.sum_mul,hSum,one_mul,hD,sub_zero]
  have hFsum : (∑ k∈V,w k*feature five (gram five s (x+b k)) (gram five u (y+d k))
      (gram five v (z+f k)) j) = ∑ k∈V,w k*F k 1 := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hF1]
  change |(∑ k∈V,w k*feature five (gram five s (x+b k)) (gram five u (y+d k)) (gram five v (z+f k)) j)-A| ≤ _
  rw [hFsum,he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let C₀ := (2:ℝ)^(i+l)*leftC five i l/2
  let C₁ := (2:ℝ)^(i+l)*rightC five i l/2
  let C₂ := (2:ℝ)^(i+l)*ρ five/2
  calc
    _ = ∑ k∈V,w k*|R k| := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [abs_mul,abs_of_nonneg (hw k hk)]
    _ ≤ ∑ k∈V, ((w k*(b k)^2)*C₀+(w k*(d k)^2)*C₁+(w k*(f k)^2)*C₂) := by
      apply Finset.sum_le_sum
      intro k hk
      have hr := mul_le_mul_of_nonneg_left
        (feat_remainder five _ _ _ (abs_sg s) (abs_sg u) (abs_sg v) j x (b k) y (d k) z (f k)) (hw k hk)
      change w k*|R k| ≤ _ at hr
      calc
        _ ≤ w k*((2:ℝ)^(i+l)*((b k)^2*leftC five i l+(d k)^2*rightC five i l+(f k)^2*ρ five)/2) := hr
        _ = _ := by simp only [C₀,C₁,C₂]; ring
    _ = (∑ k∈V,w k*(b k)^2)*C₀+(∑ k∈V,w k*(d k)^2)*C₁+(∑ k∈V,w k*(f k)^2)*C₂ := by
      simp only [Finset.sum_add_distrib,←Finset.sum_mul]
    _ ≤ ((width five)^2/4)*C₀+((width five)^2/4)*C₁+((width five)^2/4)*C₂ := by
      have h₀ : 0≤ C₀ := by unfold C₀; have h := left_nonneg five i l; positivity
      have h₁ : 0≤ C₁ := by unfold C₁; have h := right_nonneg five i l; positivity
      have h₂ : 0≤ C₂ := by unfold C₂; have h := rho_nonneg five; positivity
      gcongr
    _ = (width five)^2/8*(2:ℝ)^(i+l)*(leftC five i l+rightC five i l+ρ five) := by
      dsimp [C₀,C₁,C₂]; ring
    _ ≤ _ := cap five j

theorem weighted_dual_pos (V : Finset ι) (w b d f : ι → ℝ)
    (hw : ∀ k ∈ V, 0≤ w k) (hSum : ∑ k ∈ V, w k = 1)
    (hb : ∑ k ∈ V, w k*b k = 0) (hd : ∑ k ∈ V, w k*d k = 0)
    (hf : ∑ k ∈ V, w k*f k = 0)
    (hb2 : ∑ k ∈ V, w k*(b k)^2 ≤ (width five)^2/4)
    (hd2 : ∑ k ∈ V, w k*(d k)^2 ≤ (width five)^2/4)
    (hf2 : ∑ k ∈ V, w k*(f k)^2 ≤ (width five)^2/4)
    (s u v : Bool) (x y z : ℝ) (W L : Sphere4Small16.W) (degA degB ε K : ℤ)
    (hL : ∀ k : Fin 14, allowOrd five ((P k).1+(P k).2) ≤ L (ix k))
    (hL0 : ∀ k : Fin 16, 0≤ L k)
    (h : ∀ k ∈ V, 0< w k → margin W L <
        dual five W (gram five s (x+b k)) (gram five u (y+d k))
          (gram five v (z+f k)) s u v degA degB ε K) :
    0 < dual five W (gram five s x) (gram five u y) (gram five v z) s u v degA degB ε K := by
  let F (j : Fin 14) (k : ι) :=
    feature five (gram five s (x+b k)) (gram five u (y+d k)) (gram five v (z+f k)) j
  let A (j : Fin 14) := feature five (gram five s x) (gram five u y) (gram five v z) j
  let T (k : ι) := dual five W (gram five s (x+b k)) (gram five u (y+d k))
    (gram five v (z+f k)) s u v degA degB ε K
  let C := dual five W (gram five s x) (gram five u y) (gram five v z) s u v degA degB ε K
  let E (j : Fin 14) := (∑ k∈V, w k * F j k)-A j
  have hq : 0<(Q:ℝ) := by norm_num [Sphere4D7Error.Q]
  have hE (j : Fin 14) : |E j| ≤ ((L (ix j):ℝ)-1000)/(Q:ℝ) := by
    apply (weighted_feature five V w b d f hw hSum hb hd hf hb2 hd2 hf2 s u v x y z j).trans
    have hh : ((allowOrd five ((P j).1+(P j).2):ℤ):ℝ) ≤ (L (ix j):ℝ) := by exact_mod_cast hL j
    exact div_le_div_of_nonneg_right (sub_le_sub_right hh 1000) hq.le
  let U := exactPart five W s u v degA degB ε K
  have hTk (k : ι) : T k = (∑ j : Fin 14,(W (ix j):ℝ)*F j k) + U := rfl
  have hC : C = (∑ j : Fin 14,(W (ix j):ℝ)*A j) + U := rfl
  have eqsum : (∑ k∈V, w k * (∑ j : Fin 14,(W (ix j) : ℝ)*F j k)) =
      ∑ j : Fin 14,(W (ix j) : ℝ)*(∑ k∈V,w k*F j k) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    ring
  have he : (∑ k∈V, w k*T k)-C = ∑ j : Fin 14, (W (ix j):ℝ)*E j := by
    calc
      _ = (∑ k∈V,w k*(∑ j : Fin 14,(W (ix j) : ℝ)*F j k)) -
          (∑ j : Fin 14,(W (ix j):ℝ)*A j) := by
        simp only [hC,hTk,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hSum,one_mul]
        ring
      _ = _ := by
        rw [eqsum,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [E]
        ring
  have hbound : (∑ j : Fin 14, |(W (ix j):ℝ)| * (((L (ix j):ℝ)-1000)/(Q:ℝ))) ≤ margin W L := by
    unfold margin
    let em : Fin 14 ↪ Fin 16 := ⟨ix, fun _ _ h => Fin.ext (congrArg (fun q : Fin 16 => q.val) h)⟩
    have hm : (∑ k : Fin 14, |(W (ix k) : ℝ)| * (L (ix k):ℝ)/(Q:ℝ)) ≤
        ∑ k : Fin 16, |(W k : ℝ)| * (L k:ℝ)/(Q:ℝ) := by
      have hh := Finset.sum_le_sum_of_subset_of_nonneg
        (f:=fun k : Fin 16 => |(W k : ℝ)| * (L k:ℝ)/(Q:ℝ))
        (Finset.subset_univ (Finset.univ.map em))
        (fun k _ _ => div_nonneg
          (mul_nonneg (abs_nonneg _) (by exact_mod_cast hL0 k : (0:ℝ)≤(L k:ℝ))) hq.le)
      rw [Finset.sum_map] at hh
      exact hh
    calc
      _ = (∑ k : Fin 14, |(W (ix k) : ℝ)| * (L (ix k):ℝ)/(Q:ℝ)) -
          (∑ k : Fin 14, |(W (ix k) : ℝ)| * 1000/(Q:ℝ)) := by
        rw [←Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        ring
      _ ≤ _ := sub_le_sub_right hm _
  have hu : (∑ k∈V,w k*T k)-C ≤ margin W L := by
    rw [he]
    apply (le_abs_self _).trans
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ hbound
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hE j) (abs_nonneg ((W (ix j):ℤ):ℝ))
  have hpos : 0 < ∑ k∈V, w k*(T k-margin W L) := by
    apply Finset.sum_pos'
    · intro k hk
      by_cases hz : w k=0
      · simp [hz]
      · have hp := lt_of_le_of_ne (hw k hk) (Ne.symm hz)
        exact mul_nonneg hp.le (sub_nonneg.mpr ((h k hk hp).le))
    · by_contra hh
      have zz (k : ι) (hk : k ∈ V) : w k=0 := by
        by_contra hk0
        apply hh
        have hp := lt_of_le_of_ne (hw k hk) (Ne.symm hk0)
        exact ⟨k,hk,mul_pos hp (sub_pos.mpr (h k hk hp))⟩
      have ee : ∑ k∈V,w k=0 := Finset.sum_eq_zero zz
      linarith only [ee,hSum]
  have hx : (∑ k∈V,w k*(T k-margin W L))=(∑ k∈V,w k*T k)-margin W L := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hSum,one_mul]
  change 0< C
  linarith only [hu,hpos,hx]

end Sphere4LowInterp
end

-- Sphere4SmallInterpolateGrid
section
open scoped BigOperators

namespace Sphere4SmallInterpolateGrid

open Sphere4SmallLayers Sphere4Small16

theorem width_eq (five : Bool) : Sphere4LowInterp.width five = Sphere4SmallLayers.width five := by
  cases five <;> norm_num [Sphere4LowInterp.width,Sphere4SmallLayers.width,Sphere4SmallTable.radius]

theorem gram_eq (five b : Bool) (x : ℝ) :
    gram five b x = Sphere4LowInterp.gram five b (Sphere4LowInterp.width five*x) := by
  unfold gram Sphere4LowInterp.gram Sphere4LowDiff.g Sphere4LowDiff.rad Sphere4LowDiff.alph
  rw [width_eq]
  rfl

theorem interp (five a b σ : Bool) (W L : Sphere4Small16.W) (degA degB ε K : ℤ)
    (x y : ℝ) (T : Sphere4Grid.Triangle x y)
    (hL : ∀ k : Fin 14, Sphere4LowInterp.allowOrd five ((P k).1+(P k).2) ≤ L (ix k))
    (hL0 : ∀ k : Fin 16, 0≤ L k)
    (hv : ∀ i, 0< T.w i → margin W L < dual five W (gram five a (T.v i))
      (gram five b (T.u i)) (gram five σ (T.v i-T.u i : ℤ)) a b σ degA degB ε K) :
    0 < dual five W (gram five a y) (gram five b x) (gram five σ (y-x)) a b σ degA degB ε K := by
  let d := Sphere4LowInterp.width five
  let E (j i : Fin 3) := d*T.err i j
  have zero (j : Fin 3) : ∑ i,T.w i*E j i=0 := by
    simp only [E,mul_left_comm (T.w _) d,←Finset.mul_sum,T.err_mean,mul_zero]
  have var (j : Fin 3) : ∑ i,T.w i*(E j i)^2 ≤ d^2/4 := by
    simp only [E,mul_pow,mul_left_comm (T.w _) (d^2),←Finset.mul_sum]
    calc
      d^2 * (∑ i, T.w i*(T.err i j)^2) ≤ d^2*(1/4) :=
        mul_le_mul_of_nonneg_left (T.err_variance j) (sq_nonneg d)
      _ = d^2/4 := by ring
  have v0 (i : Fin 3) : d*y+E 0 i = d*(T.v i : ℝ) := by
    simp [E,Sphere4Grid.Triangle.err]; ring
  have v2 (i : Fin 3) : d*x+E 2 i = d*(T.u i : ℝ) := by
    simp [E,Sphere4Grid.Triangle.err]; ring
  have v1 (i : Fin 3) : d*(y-x)+E 1 i = d*((T.v i-T.u i : ℤ) : ℝ) := by
    simp [E,Sphere4Grid.Triangle.err]; ring
  have htest (i : Fin 3) (hp : 0< T.w i) : margin W L < dual five W
      (Sphere4LowInterp.gram five a (d*y+E 0 i)) (Sphere4LowInterp.gram five b (d*x+E 2 i))
      (Sphere4LowInterp.gram five σ (d*(y-x)+E 1 i)) a b σ degA degB ε K := by
    rw [v0,v2,v1]
    have h := hv i hp
    simp only [gram_eq] at h
    exact h
  simp only [gram_eq]
  exact Sphere4LowInterp.weighted_dual_pos five Finset.univ T.w (E 0) (E 2) (E 1)
      (fun i _ => T.nonneg i) T.sum_w (zero 0) (zero 2) (zero 1) (var 0) (var 2) (var 1)
      a b σ (d*y) (d*x) (d*(y-x)) W L degA degB ε K hL hL0 (fun i _ hp => htest i hp)

end Sphere4SmallInterpolateGrid
end

-- Sphere4SmallVerifiedBridge
section
open scoped BigOperators
namespace Sphere4SmallVerifiedBridge

open Sphere4SmallLayers Sphere4SmallPacked Sphere4SmallTable Sphere4SmallStages
open Sphere4Small16 (Q W P ix score score_sound margin dual)
open Sphere4D7Interp (sg abs_sg)

def TableClose (five : Bool) : Prop :=
  ∀ s (h : ℕ), h< period five → ∀ i≤4,
    |(signed five s h i : ℝ)-(Q : ℝ)*(gram five s h)^i| ≤ 2

theorem gram_eq_g (five s : Bool) (x : ℝ) :
    gram five s x = Sphere4LowDiff.g five (sg s) (width five*x) := rfl

theorem gram_abs (five s : Bool) (x : ℝ) : |gram five s x|≤1 := by
  rw [gram_eq_g]
  have h := Sphere4LowDiff.abs_g five (sg s) (width five*x) (abs_sg s)
  cases five <;> norm_num [Sphere4LowDiff.x0] at h <;> linarith

private theorem allowance_pos (five : Bool) :
    ∀ k : Fin 16, 0 ≤ finW (allow five) k := by
  intro k
  cases five <;> fin_cases k <;> decide

private theorem allowance_ord (five : Bool) :
    ∀ k : Fin 14, Sphere4LowInterp.allowOrd five ((P k).1+(P k).2) ≤ finW (allow five) (ix k) := by
  intro k
  cases five <;> fin_cases k <;> decide

private theorem signed_bdd (five s : Bool) (h : ℕ) (hh : h< period five) (i : ℕ) (hi : i≤4) :
    |(signed five s h i : ℝ)/(Q:ℝ)|≤2 := by
  have hp : (0:ℝ)<(Q:ℝ) := by norm_num [Q,Sphere4D7Error.Q]
  have he := Sphere4SmallPacked.align_bound five s h hh i hi
  have hsign : |(Sphere4D7Core.sign s i : ℝ)|=1 := by unfold Sphere4D7Core.sign; split <;> norm_num
  rw [abs_div,abs_of_pos hp,signed,Int.cast_mul,abs_mul,hsign,one_mul]
  apply (div_le_iff₀ hp).mpr
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  have hR : (F five s h i : ℝ) ≤ 1000000000000 := by exact_mod_cast he
  norm_num [Q,Sphere4D7Error.Q]
  linarith

private theorem guard_at_vertex {x y : ℝ} (T : Sphere4Grid.Triangle x y)
    (five u v a b σ : Bool) (i : Fin 3) (hi : 0< T.w i)
    (hG : 0≤ gramDet (gram five a y) (gram five b x) (gram five σ (y-x)))
    (j : ℕ) (hj : T.v i-T.u i=(j:ℤ)) (hjb : j< period five)
    (close : TableClose five) :
    0≤ guard five u v (signed five a (node five (T.v i)).val)
      (signed five b (node five (T.u i)).val) (signed five σ j) := by
  cases five
  · have e₁ := supported_close T.w T.v y T.nonneg T.sum_w T.sum_v T.v_width i hi
    have e₂ := supported_close T.w T.u x T.nonneg T.sum_w T.sum_u T.u_width i hi
    have e₃ := supported_close T.w (fun j => T.v j-T.u j) (y-x)
      T.nonneg T.sum_w T.sum_diff T.diff_width i hi
    let d := Real.pi/144
    have ed : width false = d := by norm_num [width,radius,d]
    have hd : 0 ≤ d := by unfold d; positivity
    have bound (r s : ℝ) (h : |r-s|≤1) : |d*r-d*s|≤ Real.pi/144 := by
      rw [←mul_sub,abs_mul,abs_of_nonneg hd]
      simpa [d] using mul_le_mul_of_nonneg_left h hd
    have hG' : 0≤ Sphere4LowDiff.gramDet
        (Sphere4LowDiff.g false (sg a) (d*y))
        (Sphere4LowDiff.g false (sg b) (d*x))
        (Sphere4LowDiff.g false (sg σ) (d*(y-x))) := by
      simpa only [gramDet,Sphere4LowDiff.gramDet,gram_eq_g,ed] using hG
    have hsmall := Sphere4LowDiff.gram_grid_d4 (sg a) (sg b) (sg σ)
      (d*y) (d*x) (d*(y-x)) (d*(T.v i:ℝ)) (d*(T.u i:ℝ)) (d*((T.v i-T.u i:ℤ):ℝ))
      (abs_sg a) (abs_sg b) (abs_sg σ) (bound _ _ e₁) (bound _ _ e₂) (bound _ _ e₃) hG'
    have hh : -(42/5:ℝ)/144 ≤ gramDet
        (gram false a (node false (T.v i)).val)
        (gram false b (node false (T.u i)).val) (gram false σ j) := by
      rw [gram_node,gram_node]
      simpa only [gramDet,Sphere4LowDiff.gramDet,gram_eq_g,ed,hj,Int.cast_natCast] using hsmall
    exact Sphere4SmallGram.guard_d4 u v _ _ _ _ _ _
      (gram_abs _ _ _) (gram_abs _ _ _) (gram_abs _ _ _)
      (fun k hk => close _ _ (node false (T.v i)).isLt k (by omega))
      (fun k hk => close _ _ (node false (T.u i)).isLt k (by omega))
      (fun k hk => close _ _ hjb k (by omega)) hh
  · simp [Sphere4SmallPacked.guard,guarded]

theorem bridge (five : Bool) (close : TableClose five) : Bridge five := by
  intro old live u v σ c ε cut wp wm liveCover hε ok f a b x y hx hy hl hr _X _Y _Z hG
  obtain ⟨T⟩ := Sphere4Grid.triangle_exists x y
  have one (i : Fin 3) (hi : 0< T.w i) :
      margin (finW wp) (finW (allow five)) <
        dual five (finW wp) (gram five a (T.v i)) (gram five b (T.u i))
          (gram five σ ((T.v i-T.u i:ℤ):ℝ)) a b σ (deg five u) (deg five v) ε cut ∧
      margin (finW wm) (finW (allow five)) <
        dual five (finW wm) (gram five a (T.v i)) (gram five b (T.u i))
          (gram five σ ((T.v i-T.u i:ℤ):ℝ)) a b σ (deg five u) (deg five v) (-ε) (cut+1) := by
    obtain ⟨hv,hu,e⟩ := covered_tri T five old u v f a b c hx hy hl hr i hi
    have hj : ∃ j : ℕ, (j=c.val ∨ j=c.val+1) ∧ T.v i-T.u i=(j:ℤ) := by
      rcases e with e|e
      · exact ⟨c.val,Or.inl rfl,e⟩
      · exact ⟨c.val+1,Or.inr rfl,by push_cast; exact e⟩
    obtain ⟨j,hj,hd⟩ := hj
    let h := node five (T.v i)
    let l := node five (T.u i)
    have hj' : j< period five := by have hc := c.isLt; cases five <;> norm_num [radius,period] at hc ⊢ <;> omega
    have H := cell_scores five live u v σ c.val ε cut wp wm a b f h.val l.val j ok l.isLt hj
      (node_add_slot five _ _ j hd) (liveCover u f a h hv) (liveCover v f b l hu)
      (guard_at_vertex T five u v a b σ i hi hG j hd hj' close)
    have applySound (w : W) (p K : ℤ)
        (hs : 0 < score five w (signed five a h.val) (signed five b l.val) (signed five σ j)
          a b σ (deg five u) (deg five v) p K (finW (allow five))) :
        margin w (finW (allow five)) <
          dual five w (gram five a (T.v i)) (gram five b (T.u i))
            (gram five σ ((T.v i-T.u i:ℤ):ℝ)) a b σ (deg five u) (deg five v) p K := by
      have pw := score_sound five w _ _ _ _ _ _ a b σ (deg five u) (deg five v) p K (finW (allow five))
        (close _ _ h.isLt) (close _ _ l.isLt) (close _ _ hj') (signed_bdd _ _ _ h.isLt) (gram_abs _ _ _) hs
      dsimp only [h,l] at pw
      rw [gram_node,gram_node] at pw
      simpa only [hd,Int.cast_natCast] using pw
    exact ⟨applySound _ _ _ H.1,applySound _ _ _ H.2⟩
  exact ⟨Sphere4SmallInterpolateGrid.interp five a b σ (finW wp) (finW (allow five))
      (deg five u) (deg five v) ε cut x y T (allowance_ord five) (allowance_pos five)
      (fun i hi => (one i hi).1),
    Sphere4SmallInterpolateGrid.interp five a b σ (finW wm) (finW (allow five))
      (deg five u) (deg five v) (-ε) (cut+1) x y T (allowance_ord five) (allowance_pos five)
      (fun i hi => (one i hi).2)⟩

end Sphere4SmallVerifiedBridge
end

-- Sphere4SmallDual
section
open scoped BigOperators
namespace Sphere4SmallDual

open Sphere4Projection Sphere4Angles Sphere4Small16

variable {ι ν : Type*} [Fintype ι] [Fintype ν] [DecidableEq ν]

private theorem size_pos (five : Bool) : 0 < (n five : ℝ) := by
  cases five <;> norm_num [n]

private def common (a b : Bool) : ℤ := if a && b then 1 else 0

private theorem common_cast (a b : Bool) : (common a b : ℝ) = (bit a : ℝ)*(bit b : ℝ) := by
  cases a <;> cases b <;> norm_num [common, Sphere4D7Error.bit]

omit [Fintype ι] in
private theorem sum_dual (five : Bool) (s : Finset ι) (hs : (s.card : ℝ) = (n five : ℝ))
    (w : W) (X Y : ι → ℝ) (Z : ℝ) (a b : ι → Bool) (σ : Bool) (degA degB ε K : ℤ)
    (sa : ∑ j ∈ s, (bit (a j) : ℝ) = (degA : ℝ)-(bit σ : ℝ))
    (sb : ∑ j ∈ s, (bit (b j) : ℝ) = (degB : ℝ)-(bit σ : ℝ))
    (hM : ∀ k : Fin 14, ∑ j∈s, feature five (X j) (Y j) Z k = 0) :
    (∑ j ∈ s, dual five w (X j) (Y j) Z (a j) (b j) σ degA degB ε K) =
      (ε : ℝ)*((↑(∑ j ∈ s, common (a j) (b j)) : ℝ) - (K : ℝ)) := by
  have hn : (n five : ℝ) ≠ 0 := (size_pos five).ne'
  have h1 : (∑ j∈s, (((bit (a j) : ℝ)+(bit (b j) : ℝ))/2 -
      (((degA : ℝ)+degB-2*(bit σ : ℝ))/(2*(n five : ℝ))))) = 0 := by
    simp only [Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
      sa,sb,Finset.sum_const,nsmul_eq_mul,hs]
    field_simp; ring
  have h2 : (∑ j∈s, ((bit (a j) : ℝ) - (bit (b j) : ℝ) -
      (((degA : ℝ)-degB)/(n five : ℝ)))) = 0 := by
    simp only [Finset.sum_sub_distrib,sa,sb,Finset.sum_const,nsmul_eq_mul,hs]
    field_simp; ring
  have h3 : (∑ j∈s, ((bit (a j) : ℝ)*(bit (b j) : ℝ) - (K : ℝ)/(n five : ℝ))) =
      (↑(∑ j∈s, common (a j) (b j)) : ℝ) - (K : ℝ) := by
    simp only [Finset.sum_sub_distrib,← common_cast,Finset.sum_const,nsmul_eq_mul,hs,Int.cast_sum]
    field_simp
  unfold dual exactPart
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,h1,h2,h3,mul_zero,zero_add]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hM,mul_zero,Finset.sum_const_zero,zero_add]

omit [Fintype ι] in
private theorem contradiction {five : Bool} {s : Finset ι}
    (hs : (s.card : ℝ) = (n five : ℝ))
    (X Y : ι → ℝ) (Z : ℝ) (a b : ι → Bool) (σ : Bool) (degA degB : ℤ)
    (sa : ∑ j ∈ s, (bit (a j) : ℝ) = (degA : ℝ)-(bit σ : ℝ))
    (sb : ∑ j ∈ s, (bit (b j) : ℝ) = (degB : ℝ)-(bit σ : ℝ))
    (hM : ∀ k : Fin 14, ∑ j∈s, feature five (X j) (Y j) Z k = 0)
    (wp wm : W) (k p : ℤ) (hp : 0< p)
    (h₁ : ∀ j∈s, 0 < dual five wp (X j) (Y j) Z (a j) (b j) σ degA degB p k)
    (h₂ : ∀ j∈s, 0 < dual five wm (X j) (Y j) Z (a j) (b j) σ degA degB (-p) (k+1)) :
    False := by
  have hspos : 0 < s.card := by
    exact_mod_cast (hs ▸ size_pos five : 0 < (s.card : ℝ))
  obtain h₁ := Finset.sum_pos h₁ (Finset.card_pos.mp hspos)
  obtain h₂ := Finset.sum_pos h₂ (Finset.card_pos.mp hspos)
  rw [sum_dual five s hs wp X Y Z a b σ degA degB p k sa sb hM] at h₁
  rw [sum_dual five s hs wm X Y Z a b σ degA degB (-p) (k+1) sa sb hM] at h₂
  have hpR : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp
  have L : k < ∑ j∈s, common (a j) (b j) := by
    exact_mod_cast sub_pos.mp ((mul_pos_iff_of_pos_left hpR).mp h₁)
  have R : (∑ j∈s, common (a j) (b j)) < k+1 := by
    rw [Int.cast_neg,neg_mul,← mul_neg,neg_sub] at h₂
    exact_mod_cast sub_pos.mp ((mul_pos_iff_of_pos_left hpR).mp h₂)
  omega

private theorem count_pruned [DecidableEq ι] (a : ι → Bool)
    (i k : ι) (hk : i ≠ k) (ha : a i=false) (deg : ℤ)
    (hdeg : (((Finset.univ : Finset ι).filter fun j => a j=true).card : ℤ)=deg) :
    ∑ j ∈ ((Finset.univ.erase i).erase k), (bit (a j) : ℝ) = (deg : ℝ)-(bit (a k) : ℝ) := by
  have he (j : ι) : (bit (a j) : ℝ) = if a j=true then 1 else 0 := by
    cases a j <;> simp [Sphere4D7Error.bit]
  have hx : ((((Finset.univ : Finset ι).filter fun j => a j=true).card : ℕ) : ℝ) =
      (deg : ℝ) := by exact_mod_cast hdeg
  have hsum : ∑ j, (bit (a j) : ℝ)=(deg : ℝ) := by
    simp only [he, ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,hx]
  have hi : i∈(Finset.univ : Finset ι) := Finset.mem_univ i
  have hj : k∈(Finset.univ : Finset ι).erase i := Finset.mem_erase.mpr ⟨hk.symm,Finset.mem_univ k⟩
  have e1 := Finset.sum_erase_add _ (fun j => (bit (a j) : ℝ)) hi
  have e2 := Finset.sum_erase_add _ (fun j => (bit (a j) : ℝ)) hj
  rw [hsum,show (bit (a i) : ℝ)=0 from by simp [ha,Sphere4D7Error.bit],add_zero] at e1
  linarith only [e1,e2]

theorem certificate_excludes_two_anchors [DecidableEq ι] (five : Bool) (X : ι → ν → ℝ)
    (hc : (Fintype.card ι : ℝ)=N five)
    (U : ∀ j, ∑ a, (X j a)^2=1)
    (h1 : ∀ a, ∑ j, X j a=0)
    (h2 : ∀ a b, ∑ j, X j a*X j b=(N five/D five)*delta a b)
    (h3 : ∀ a b c, ∑ j, X j a*X j b*X j c=0)
    (h4 : ∀ a b c e, ∑ j, X j a*X j b*X j c*X j e =
      (N five/(D five*(D five+2)))*(delta a b*delta c e+delta a c*delta b e+delta a e*delta b c))
    (i k : ι) (hik : i≠k)
    (wp wm : W) (degA degB cut p : ℤ) (hp : 0< p) :
    let G i j := dot (X i) (X j)
    let b i j := decide (H (D five) G i j < 0)
    let s := (Finset.univ.erase i).erase k
    ((((Finset.univ : Finset ι).filter fun j => b i j=true).card : ℤ)=degA) →
    ((((Finset.univ : Finset ι).filter fun j => b k j=true).card : ℤ)=degB) →
    (∀ j∈s, 0< dual five wp (G i j) (G k j) (G i k) (b i j) (b k j) (b i k) degA degB p cut) →
    (∀ j∈s, 0< dual five wm (G i j) (G k j) (G i k) (b i j) (b k j) (b i k) degA degB (-p) (cut+1)) →
    False := by
  dsimp only
  intro hdA hdB hwp hwm
  let G i j := dot (X i) (X j)
  let b (i j : ι) : Bool := decide (H (D five) G i j < 0)
  let s := (Finset.univ.erase i).erase k
  have M := paired_of_coordinate_moments X U h1 h2 h3 h4
  have bs (i j : ι) : b i j=b j i := by
    have hh : H (D five) G i j = H (D five) G j i := by
      unfold H
      rw [show G i j = G j i from M.symm i j]
    by_cases hn : H (D five) G i j < 0
    · have hh' := hh ▸ hn
      simp [b,hn,hh']
    · have hh' := hh ▸ hn
      simp [b,hn,hh']
  have hd (i : ι) : b i i=false := by
    have hh : H (D five) G i i = D five+3 := by
      unfold H
      rw [show G i i = 1 from M.diag i]
      ring
    dsimp only [b]
    apply decide_eq_false_iff_not.mpr
    rw [hh]
    cases five <;> norm_num [D]
  have eqs : s=(Finset.univ.erase k).erase i := by
    ext j
    simp only [s,Finset.mem_erase,Finset.mem_univ,and_true]
    exact and_comm
  have hS : (s.card : ℝ) = (n five : ℝ) := by
    have hj : k∈(Finset.univ : Finset ι).erase i := Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_univ k⟩
    have hn : 2 ≤ Fintype.card ι := by
      have hNN : (2:ℝ) ≤ N five := by cases five <;> norm_num [N]
      rw [←hc] at hNN
      exact_mod_cast hNN
    have hCard : s.card = Fintype.card ι - 2 := by
      rw [show s=(Finset.univ.erase i).erase k by rfl,Finset.card_erase_of_mem hj,
        Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
      omega
    rw [hCard,Nat.cast_sub hn,hc]
    cases five <;> norm_num [N,n]
  have ca := count_pruned (b i) i k hik (hd i) degA hdA
  have cb : ∑ j∈s, (bit (b k j) : ℝ)=(degB : ℝ)-(bit (b i k) : ℝ) := by
    rw [eqs, bs i k]
    exact count_pruned (b k) k i hik.symm (hd k) degB hdB
  have erased (l : Fin 14) : ∑ j∈s, feature five (G i j) (G k j) (G i k) l = 0 := by
    have hh : (P l).1+(P l).2≤4 := by fin_cases l <;> decide
    have hm := erased_two_anchor_moment G (N five) (D five) M.diag M.symm i k hik _ _
      (two_anchor_moment X hc U h1 h2 h3 h4 i k hh)
    change (∑ j ∈ s, (G i j)^((P l).1)*(G k j)^((P l).2)) = _ at hm
    unfold feature
    simp only [← Finset.mul_sum,Finset.sum_sub_distrib,hm,Finset.sum_const,nsmul_eq_mul,hS]
    field_simp [ne_of_gt (size_pos five)]
    simp
  exact contradiction hS (G i) (G k) (G i k) (b i) (b k) (b i k) degA degB ca cb erased wp wm cut p hp hwp hwm

end Sphere4SmallDual
end

-- Sphere4FourFiveRow
section
open scoped BigOperators
namespace Sphere4Projection

private theorem row4_0 (t y : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1)
    (he : y^2 = 4+3 - (4 * ((4 : ℝ)+2) / 4)*t) :
    (-16 : ℝ) + (-30 : ℝ)*t + (-15 : ℝ)*t^2 + (34 : ℝ)*y + (6 : ℝ)*(t*y)
      ≤ (100 : ℝ)*(if y < 0 then -1 else 1) := by
  have ht : t = (7-y^2) * 4 / 24 := by linarith only [he]
  have habs : (1 : ℝ) ≤ |y| ∧ |y| ≤ (361/100 : ℝ) := by
    constructor
    · have H : (1 : ℝ)^2 ≤ y^2 := by linarith only [he,hr]
      simpa only [abs_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)] using sq_le_sq.mp H
    · have H : y^2 ≤ (361/100 : ℝ)^2 := by linarith only [he,hl]
      simpa only [abs_of_nonneg (show (0:ℝ) ≤ 361/100 by norm_num)] using sq_le_sq.mp H
  rw [ht]
  apply sub_nonneg.mp
  by_cases hy : y < 0
  · rw [if_pos hy]
    have hy_bounds : (1 : ℝ) ≤ (-y) ∧ (-y) ≤ (361/100 : ℝ) := by
      simpa only [abs_of_neg hy] using habs
    have hg₁ : 0 ≤ (-y) - (1 : ℝ) := by linarith only [hy_bounds.1]
    have hg₂ : 0 ≤ (361/100 : ℝ) - (-y) := by linarith only [hy_bounds.2]
    calc
      0 ≤ (100000000/4640470641 : ℝ) * ((-y) - (1 : ℝ))^0 * ((361/100 : ℝ) - (-y))^4 + (5098000000/4640470641 : ℝ) * ((-y) - (1 : ℝ))^1 * ((361/100 : ℝ) - (-y))^3 + (2324540000/1546823547 : ℝ) * ((-y) - (1 : ℝ))^2 * ((361/100 : ℝ) - (-y))^2 + (238545400/4640470641 : ℝ) * ((-y) - (1 : ℝ))^3 * ((361/100 : ℝ) - (-y))^1 + (785819335/18561882564 : ℝ) * ((-y) - (1 : ℝ))^4 * ((361/100 : ℝ) - (-y))^0 := by positivity
      _ = _ := by ring
  · rw [if_neg hy]
    have hy_bounds : (1 : ℝ) ≤ y ∧ y ≤ (361/100 : ℝ) := by
      simpa only [abs_of_nonneg (le_of_not_gt hy)] using habs
    have hg₁ : 0 ≤ y - (1 : ℝ) := by linarith only [hy_bounds.1]
    have hg₂ : 0 ≤ (361/100 : ℝ) - y := by linarith only [hy_bounds.2]
    calc
      0 ≤ (12100000000/4640470641 : ℝ) * (y - (1 : ℝ))^0 * ((361/100 : ℝ) - y)^4 + (33262000000/4640470641 : ℝ) * (y - (1 : ℝ))^1 * ((361/100 : ℝ) - y)^3 + (7850960000/1546823547 : ℝ) * (y - (1 : ℝ))^2 * ((361/100 : ℝ) - y)^2 + (460981600/4640470641 : ℝ) * (y - (1 : ℝ))^3 * ((361/100 : ℝ) - y)^1 + (14524135/18561882564 : ℝ) * (y - (1 : ℝ))^4 * ((361/100 : ℝ) - y)^0 := by positivity
      _ = _ := by ring

private theorem row4_1 (t y : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1)
    (he : y^2 = 4+3 - (4 * ((4 : ℝ)+2) / 4)*t) :
    (-25 : ℝ) + (-103 : ℝ)*t + (-321 : ℝ)*t^2 + (-385 : ℝ)*y + (-166 : ℝ)*(t*y)
      ≤ (-1000 : ℝ)*(if y < 0 then -1 else 1) := by
  have ht : t = (7-y^2) * 4 / 24 := by linarith only [he]
  have habs : (1 : ℝ) ≤ |y| ∧ |y| ≤ (361/100 : ℝ) := by
    constructor
    · have H : (1 : ℝ)^2 ≤ y^2 := by linarith only [he,hr]
      simpa only [abs_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)] using sq_le_sq.mp H
    · have H : y^2 ≤ (361/100 : ℝ)^2 := by linarith only [he,hl]
      simpa only [abs_of_nonneg (show (0:ℝ) ≤ 361/100 by norm_num)] using sq_le_sq.mp H
  rw [ht]
  apply sub_nonneg.mp
  by_cases hy : y < 0
  · rw [if_pos hy]
    have hy_bounds : (1 : ℝ) ≤ (-y) ∧ (-y) ≤ (361/100 : ℝ) := by
      simpa only [abs_of_neg hy] using habs
    by_cases hy0 : (-y) ≤ (187/100 : ℝ)
    · have hg₁ : 0 ≤ (-y) - (1 : ℝ) := by linarith only [hy_bounds.1]
      have hg₂ : 0 ≤ (187/100 : ℝ) - (-y) := by linarith only [hy0]
      calc
        0 ≤ (89800000000/57289761 : ℝ) * ((-y) - (1 : ℝ))^0 * ((187/100 : ℝ) - (-y))^4 + (294472000000/57289761 : ℝ) * ((-y) - (1 : ℝ))^1 * ((187/100 : ℝ) - (-y))^3 + (114733235000/19096587 : ℝ) * ((-y) - (1 : ℝ))^2 * ((187/100 : ℝ) - (-y))^2 + (168353929000/57289761 : ℝ) * ((-y) - (1 : ℝ))^3 * ((187/100 : ℝ) - (-y))^1 + (117348230809/229159044 : ℝ) * ((-y) - (1 : ℝ))^4 * ((187/100 : ℝ) - (-y))^0 := by positivity
        _ = _ := by ring
    by_cases hy1 : (-y) ≤ (137/50 : ℝ)
    · have hg₁ : 0 ≤ (-y) - (187/100 : ℝ) := by linarith only [hy0]
      have hg₂ : 0 ≤ (137/50 : ℝ) - (-y) := by linarith only [hy1]
      calc
        0 ≤ (117348230809/229159044 : ℝ) * ((-y) - (187/100 : ℝ))^0 * ((137/50 : ℝ) - (-y))^4 + (66342532618/57289761 : ℝ) * ((-y) - (187/100 : ℝ))^1 * ((137/50 : ℝ) - (-y))^3 + (12721838618/19096587 : ℝ) * ((-y) - (187/100 : ℝ))^2 * ((137/50 : ℝ) - (-y))^2 + (865518472/57289761 : ℝ) * ((-y) - (187/100 : ℝ))^3 * ((137/50 : ℝ) - (-y))^1 + (216311236/57289761 : ℝ) * ((-y) - (187/100 : ℝ))^4 * ((137/50 : ℝ) - (-y))^0 := by positivity
        _ = _ := by ring
    have hg₁ : 0 ≤ (-y) - (137/50 : ℝ) := by linarith only [hy1]
    have hg₂ : 0 ≤ (361/100 : ℝ) - (-y) := by linarith only [hy_bounds.2]
    calc
      0 ≤ (216311236/57289761 : ℝ) * ((-y) - (137/50 : ℝ))^0 * ((361/100 : ℝ) - (-y))^4 + (864971416/57289761 : ℝ) * ((-y) - (137/50 : ℝ))^1 * ((361/100 : ℝ) - (-y))^3 + (12721291562/19096587 : ℝ) * ((-y) - (137/50 : ℝ))^2 * ((361/100 : ℝ) - (-y))^2 + (82855268686/57289761 : ℝ) * ((-y) - (137/50 : ℝ))^3 * ((361/100 : ℝ) - (-y))^1 + (183403551529/229159044 : ℝ) * ((-y) - (137/50 : ℝ))^4 * ((361/100 : ℝ) - (-y))^0 := by positivity
      _ = _ := by ring
  · rw [if_neg hy]
    have hy_bounds : (1 : ℝ) ≤ y ∧ y ≤ (361/100 : ℝ) := by
      simpa only [abs_of_nonneg (le_of_not_gt hy)] using habs
    by_cases hy0 : y ≤ (187/100 : ℝ)
    · have hg₁ : 0 ≤ y - (1 : ℝ) := by linarith only [hy_bounds.1]
      have hg₂ : 0 ≤ (187/100 : ℝ) - y := by linarith only [hy0]
      calc
        0 ≤ (0 : ℝ) * (y - (1 : ℝ))^0 * ((187/100 : ℝ) - y)^4 + (742000000/1975509 : ℝ) * (y - (1 : ℝ))^1 * ((187/100 : ℝ) - y)^3 + (592795000/658503 : ℝ) * (y - (1 : ℝ))^2 * ((187/100 : ℝ) - y)^2 + (449645200/658503 : ℝ) * (y - (1 : ℝ))^3 * ((187/100 : ℝ) - y)^1 + (1320662221/7902036 : ℝ) * (y - (1 : ℝ))^4 * ((187/100 : ℝ) - y)^0 := by positivity
        _ = _ := by ring
    by_cases hy1 : y ≤ (137/50 : ℝ)
    · have hg₁ : 0 ≤ y - (187/100 : ℝ) := by linarith only [hy0]
      have hg₂ : 0 ≤ (137/50 : ℝ) - y := by linarith only [hy1]
      calc
        0 ≤ (1320662221/7902036 : ℝ) * (y - (187/100 : ℝ))^0 * ((137/50 : ℝ) - y)^4 + (1292388842/1975509 : ℝ) * (y - (187/100 : ℝ))^1 * ((137/50 : ℝ) - y)^3 + (19861046/24389 : ℝ) * (y - (187/100 : ℝ))^2 * ((137/50 : ℝ) - y)^2 + (749610568/1975509 : ℝ) * (y - (187/100 : ℝ))^3 * ((137/50 : ℝ) - y)^1 + (120704084/1975509 : ℝ) * (y - (187/100 : ℝ))^4 * ((137/50 : ℝ) - y)^0 := by positivity
        _ = _ := by ring
    have hg₁ : 0 ≤ y - (137/50 : ℝ) := by linarith only [hy1]
    have hg₂ : 0 ≤ (361/100 : ℝ) - y := by linarith only [hy_bounds.2]
    calc
      0 ≤ (120704084/1975509 : ℝ) * (y - (137/50 : ℝ))^0 * ((361/100 : ℝ) - y)^4 + (24002456/219501 : ℝ) * (y - (137/50 : ℝ))^1 * ((361/100 : ℝ) - y)^3 + (2659778/658503 : ℝ) * (y - (137/50 : ℝ))^2 * ((361/100 : ℝ) - y)^2 + (9793934/1975509 : ℝ) * (y - (137/50 : ℝ))^3 * ((361/100 : ℝ) - y)^1 + (152996767/2634012 : ℝ) * (y - (137/50 : ℝ))^4 * ((361/100 : ℝ) - y)^0 := by positivity
      _ = _ := by ring

theorem row_degree_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → ι → ℝ) (hN : Fintype.card ι = 16) (I : Identities 16 4 G) (i : ι) :
    ((Finset.univ : Finset ι).filter fun j => H 4 G i j < 0).card = 6 ∨
    ((Finset.univ : Finset ι).filter fun j => H 4 G i j < 0).card = 7 := by
  classical
  let s := (Finset.univ : Finset ι).erase i
  have hs : s.card = 15 := by
    simp [s, Finset.card_erase_of_mem, hN]
  let n := (s.filter fun j => H 4 G i j < 0).card
  let e (j : ι) : ℝ := if H 4 G i j < 0 then -1 else 1
  have nsum : (∑ j ∈ s, (if H 4 G i j < 0 then (1 : ℝ) else 0)) = (n : ℝ) := by
    rw [← Finset.sum_filter]
    simp [n]
  have esum : (∑ j ∈ s, e j) = 15 - 2*(n : ℝ) := by
    have he j : e j = 1 - 2*(if H 4 G i j < 0 then (1 : ℝ) else 0) := by
      dsimp [e]
      split <;> norm_num
    simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one, hs, nsum]
  have pp := Finset.sum_le_sum (s := s) fun j hj =>
    row4_0 _ _ (I.cBound i j).1 (I.cBound i j).2 (I.entrySq i j (Finset.ne_of_mem_erase hj).symm)
  have pn := Finset.sum_le_sum (s := s) fun j hj =>
    row4_1 _ _ (I.cBound i j).1 (I.cBound i j).2 (I.entrySq i j (Finset.ne_of_mem_erase hj).symm)
  obtain ⟨h1,h2,h3,h4⟩ := erased_row_moments G I i
  change (∑ j ∈ s, C 16 4 G i j) = _ at h1
  change (∑ j ∈ s, (C 16 4 G i j)^2) = _ at h2
  change (∑ j ∈ s, H 4 G i j) = _ at h3
  change (∑ j ∈ s, C 16 4 G i j*H 4 G i j) = _ at h4
  change _ ≤ ∑ j ∈ s, (100 : ℝ)*e j at pp
  change _ ≤ ∑ j ∈ s, (-1000 : ℝ)*e j at pn
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    h1, h2, h3, h4, esum, hs, Nat.cast_ofNat] at pp pn
  have hlo : (5 : ℝ) < n := by linarith only [pn]
  have hhi : (n : ℝ) < 8 := by linarith only [pp]
  have hloN : 5 < n := by exact_mod_cast hlo
  have hhiN : n < 8 := by exact_mod_cast hhi
  have heq : ((Finset.univ : Finset ι).filter fun j => H 4 G i j < 0).card = n := by
    have hh : ((Finset.univ : Finset ι).filter fun j => H 4 G i j < 0) =
        (s.filter fun j => H 4 G i j < 0) := by
      ext j
      by_cases hj : j = i
      · subst j
        norm_num [s,I.hDiag]
      · simp [s,hj]
    exact congrArg Finset.card hh
  rw [heq]
  omega

private theorem row5_0 (t y : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1)
    (he : y^2 = 5+3 - (4 * ((5 : ℝ)+2) / 5)*t) :
    (-22 : ℝ) + (-7 : ℝ)*t + (13 : ℝ)*t^2 + (42 : ℝ)*y + (15 : ℝ)*(t*y)
      ≤ (100 : ℝ)*(if y < 0 then -1 else 1) := by
  have ht : t = (8-y^2) * 5 / 28 := by linarith only [he]
  have habs : (77/50 : ℝ) ≤ |y| ∧ |y| ≤ (369/100 : ℝ) := by
    constructor
    · have H : (77/50 : ℝ)^2 ≤ y^2 := by linarith only [he,hr]
      simpa only [abs_of_nonneg (show (0:ℝ) ≤ 77/50 by norm_num)] using sq_le_sq.mp H
    · have H : y^2 ≤ (369/100 : ℝ)^2 := by linarith only [he,hl]
      simpa only [abs_of_nonneg (show (0:ℝ) ≤ 369/100 by norm_num)] using sq_le_sq.mp H
  rw [ht]
  apply sub_nonneg.mp
  by_cases hy : y < 0
  · rw [if_pos hy]
    have hy_bounds : (77/50 : ℝ) ≤ (-y) ∧ (-y) ≤ (369/100 : ℝ) := by
      simpa only [abs_of_neg hy] using habs
    have hg₁ : 0 ≤ (-y) - (77/50 : ℝ) := by linarith only [hy_bounds.1]
    have hg₂ : 0 ≤ (369/100 : ℝ) - (-y) := by linarith only [hy_bounds.2]
    calc
      0 ≤ (744889867/4188031225 : ℝ) * ((-y) - (77/50 : ℝ))^0 * ((369/100 : ℝ) - (-y))^4 + (26111719498/4188031225 : ℝ) * ((-y) - (77/50 : ℝ))^1 * ((369/100 : ℝ) - (-y))^3 + (124372713109/8376062450 : ℝ) * ((-y) - (77/50 : ℝ))^2 * ((369/100 : ℝ) - (-y))^2 + (11092945863/1196580350 : ℝ) * ((-y) - (77/50 : ℝ))^3 * ((369/100 : ℝ) - (-y))^1 + (88056723/1367520400 : ℝ) * ((-y) - (77/50 : ℝ))^4 * ((369/100 : ℝ) - (-y))^0 := by positivity
      _ = _ := by ring
  · rw [if_neg hy]
    have hy_bounds : (77/50 : ℝ) ≤ y ∧ y ≤ (369/100 : ℝ) := by
      simpa only [abs_of_nonneg (le_of_not_gt hy)] using habs
    have hg₁ : 0 ≤ y - (77/50 : ℝ) := by linarith only [hy_bounds.1]
    have hg₂ : 0 ≤ (369/100 : ℝ) - y := by linarith only [hy_bounds.2]
    calc
      0 ≤ (5489207067/4188031225 : ℝ) * (y - (77/50 : ℝ))^0 * ((369/100 : ℝ) - y)^4 + (7693049298/4188031225 : ℝ) * (y - (77/50 : ℝ))^1 * ((369/100 : ℝ) - y)^3 + (1776380509/8376062450 : ℝ) * (y - (77/50 : ℝ))^2 * ((369/100 : ℝ) - y)^2 + (256443163/1196580350 : ℝ) * (y - (77/50 : ℝ))^3 * ((369/100 : ℝ) - y)^1 + (155785523/1367520400 : ℝ) * (y - (77/50 : ℝ))^4 * ((369/100 : ℝ) - y)^0 := by positivity
      _ = _ := by ring

private theorem row5_1 (t y : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1)
    (he : y^2 = 5+3 - (4 * ((5 : ℝ)+2) / 5)*t) :
    (-5 : ℝ) + (-6 : ℝ)*t + (-17 : ℝ)*t^2 + (-36 : ℝ)*y + (-12 : ℝ)*(t*y)
      ≤ (-100 : ℝ)*(if y < 0 then -1 else 1) := by
  have ht : t = (8-y^2) * 5 / 28 := by linarith only [he]
  have habs : (77/50 : ℝ) ≤ |y| ∧ |y| ≤ (369/100 : ℝ) := by
    constructor
    · have H : (77/50 : ℝ)^2 ≤ y^2 := by linarith only [he,hr]
      simpa only [abs_of_nonneg (show (0:ℝ) ≤ 77/50 by norm_num)] using sq_le_sq.mp H
    · have H : y^2 ≤ (369/100 : ℝ)^2 := by linarith only [he,hl]
      simpa only [abs_of_nonneg (show (0:ℝ) ≤ 369/100 by norm_num)] using sq_le_sq.mp H
  rw [ht]
  apply sub_nonneg.mp
  by_cases hy : y < 0
  · rw [if_pos hy]
    have hy_bounds : (77/50 : ℝ) ≤ (-y) ∧ (-y) ≤ (369/100 : ℝ) := by
      simpa only [abs_of_neg hy] using habs
    by_cases hy0 : (-y) ≤ (523/200 : ℝ)
    · have hg₁ : 0 ≤ (-y) - (77/50 : ℝ) := by linarith only [hy_bounds.1]
      have hg₂ : 0 ≤ (523/200 : ℝ) - (-y) := by linarith only [hy0]
      calc
        0 ≤ (169938505232/4188031225 : ℝ) * ((-y) - (77/50 : ℝ))^0 * ((523/200 : ℝ) - (-y))^4 + (477510025968/4188031225 : ℝ) * ((-y) - (77/50 : ℝ))^1 * ((523/200 : ℝ) - (-y))^3 + (441416081062/4188031225 : ℝ) * ((-y) - (77/50 : ℝ))^2 * ((523/200 : ℝ) - (-y))^2 + (151413673023/4188031225 : ℝ) * ((-y) - (77/50 : ℝ))^3 * ((523/200 : ℝ) - (-y))^1 + (317430563777/67008499600 : ℝ) * ((-y) - (77/50 : ℝ))^4 * ((523/200 : ℝ) - (-y))^0 := by positivity
        _ = _ := by ring
    have hg₁ : 0 ≤ (-y) - (523/200 : ℝ) := by linarith only [hy0]
    have hg₂ : 0 ≤ (369/100 : ℝ) - (-y) := by linarith only [hy_bounds.2]
    calc
      0 ≤ (317430563777/67008499600 : ℝ) * ((-y) - (523/200 : ℝ))^0 * ((369/100 : ℝ) - (-y))^4 + (14603217731/8376062450 : ℝ) * ((-y) - (523/200 : ℝ))^1 * ((369/100 : ℝ) - (-y))^3 + (18159777179/8376062450 : ℝ) * ((-y) - (523/200 : ℝ))^2 * ((369/100 : ℝ) - (-y))^2 + (15150192794/598290175 : ℝ) * ((-y) - (523/200 : ℝ))^3 * ((369/100 : ℝ) - (-y))^1 + (1769468513/85470025 : ℝ) * ((-y) - (523/200 : ℝ))^4 * ((369/100 : ℝ) - (-y))^0 := by positivity
      _ = _ := by ring
  · rw [if_neg hy]
    have hy_bounds : (77/50 : ℝ) ≤ y ∧ y ≤ (369/100 : ℝ) := by
      simpa only [abs_of_nonneg (le_of_not_gt hy)] using habs
    by_cases hy0 : y ≤ (523/200 : ℝ)
    · have hg₁ : 0 ≤ y - (77/50 : ℝ) := by linarith only [hy_bounds.1]
      have hg₂ : 0 ≤ (523/200 : ℝ) - y := by linarith only [hy0]
      calc
        0 ≤ (6952557072/4188031225 : ℝ) * (y - (77/50 : ℝ))^0 * ((523/200 : ℝ) - y)^4 + (81082002928/4188031225 : ℝ) * (y - (77/50 : ℝ))^1 * ((523/200 : ℝ) - y)^3 + (158291708902/4188031225 : ℝ) * (y - (77/50 : ℝ))^2 * ((523/200 : ℝ) - y)^2 + (105808735183/4188031225 : ℝ) * (y - (77/50 : ℝ))^3 * ((523/200 : ℝ) - y)^1 + (382668314817/67008499600 : ℝ) * (y - (77/50 : ℝ))^4 * ((523/200 : ℝ) - y)^0 := by positivity
        _ = _ := by ring
    have hg₁ : 0 ≤ y - (523/200 : ℝ) := by linarith only [hy0]
    have hg₂ : 0 ≤ (369/100 : ℝ) - y := by linarith only [hy_bounds.2]
    calc
      0 ≤ (382668314817/67008499600 : ℝ) * (y - (523/200 : ℝ))^0 * ((369/100 : ℝ) - y)^4 + (171050844451/8376062450 : ℝ) * (y - (523/200 : ℝ))^1 * ((369/100 : ℝ) - y)^3 + (194883540059/8376062450 : ℝ) * (y - (523/200 : ℝ))^2 * ((369/100 : ℝ) - y)^2 + (973808982/85470025 : ℝ) * (y - (523/200 : ℝ))^3 * ((369/100 : ℝ) - y)^1 + (288853473/85470025 : ℝ) * (y - (523/200 : ℝ))^4 * ((369/100 : ℝ) - y)^0 := by positivity
      _ = _ := by ring

theorem row_degree_five {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → ι → ℝ) (hN : Fintype.card ι = 22) (I : Identities 22 5 G) (i : ι) :
    ((Finset.univ : Finset ι).filter fun j => H 5 G i j < 0).card = 8 ∨
    ((Finset.univ : Finset ι).filter fun j => H 5 G i j < 0).card = 9 := by
  classical
  let s := (Finset.univ : Finset ι).erase i
  have hs : s.card = 21 := by
    simp [s, Finset.card_erase_of_mem, hN]
  let n := (s.filter fun j => H 5 G i j < 0).card
  let e (j : ι) : ℝ := if H 5 G i j < 0 then -1 else 1
  have nsum : (∑ j ∈ s, (if H 5 G i j < 0 then (1 : ℝ) else 0)) = (n : ℝ) := by
    rw [← Finset.sum_filter]
    simp [n]
  have esum : (∑ j ∈ s, e j) = 21 - 2*(n : ℝ) := by
    have he j : e j = 1 - 2*(if H 5 G i j < 0 then (1 : ℝ) else 0) := by
      dsimp [e]
      split <;> norm_num
    simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one, hs, nsum]
  have pp := Finset.sum_le_sum (s := s) fun j hj =>
    row5_0 _ _ (I.cBound i j).1 (I.cBound i j).2 (I.entrySq i j (Finset.ne_of_mem_erase hj).symm)
  have pn := Finset.sum_le_sum (s := s) fun j hj =>
    row5_1 _ _ (I.cBound i j).1 (I.cBound i j).2 (I.entrySq i j (Finset.ne_of_mem_erase hj).symm)
  obtain ⟨h1,h2,h3,h4⟩ := erased_row_moments G I i
  change (∑ j ∈ s, C 22 5 G i j) = _ at h1
  change (∑ j ∈ s, (C 22 5 G i j)^2) = _ at h2
  change (∑ j ∈ s, H 5 G i j) = _ at h3
  change (∑ j ∈ s, C 22 5 G i j*H 5 G i j) = _ at h4
  change _ ≤ ∑ j ∈ s, (100 : ℝ)*e j at pp
  change _ ≤ ∑ j ∈ s, (-100 : ℝ)*e j at pn
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    h1, h2, h3, h4, esum, hs, Nat.cast_ofNat] at pp pn
  have hlo : (7 : ℝ) < n := by linarith only [pn]
  have hhi : (n : ℝ) < 10 := by linarith only [pp]
  have hloN : 7 < n := by exact_mod_cast hlo
  have hhiN : n < 10 := by exact_mod_cast hhi
  have heq : ((Finset.univ : Finset ι).filter fun j => H 5 G i j < 0).card = n := by
    have hh : ((Finset.univ : Finset ι).filter fun j => H 5 G i j < 0) =
        (s.filter fun j => H 5 G i j < 0) := by
      ext j
      by_cases hj : j = i
      · subst j
        norm_num [s,I.hDiag]
      · simp [s,hj]
    exact congrArg Finset.card hh
  rw [heq]
  omega

end Sphere4Projection
end

-- Sphere4FourGap
section
open scoped BigOperators
namespace Sphere4Projection

private noncomputable def fourBudget (m : Bool) (c y s : ℝ) : ℝ :=
  if m then 21/50+c-3/5*c^2-y/10-(9/20)*c*y-s
  else 1/25-c+c^2/2+y/20+(23/50)*c*y-s

private theorem pos7 (y : ℝ) (hl : 1 ≤ y) (hu : y ≤ 361/100) :
    0 ≤ fourBudget true ((7-y^2)/6) y 0 := by
  have ha : 0 ≤ y-(1) := by linarith
  have hb : 0 ≤ (361/100)-y := by linarith
  calc
    0 ≤ (1000000/171869283 : ℝ)*(y-(1))^0*((361/100)-y)^4 +
        (7000000/1546823547 : ℝ)*(y-(1))^1*((361/100)-y)^3 +
        (3507250/515607849 : ℝ)*(y-(1))^2*((361/100)-y)^2 +
        (27321515/1031215698 : ℝ)*(y-(1))^3*((361/100)-y)^1 +
        (53602601/30936470940 : ℝ)*(y-(1))^4*((361/100)-y)^0 := by positivity
    _ = _ := by simp only [fourBudget, if_true]; ring

private theorem neg7 (y : ℝ) (hl : -121/50 ≤ y) (hu : y ≤ -1) :
    0 ≤ fourBudget true ((7-y^2)/6) y 1 := by
  have ha : 0 ≤ y-(-121/50) := by linarith
  have hb : 0 ≤ (-1)-y := by linarith
  calc
    0 ≤ (2397899/254116810 : ℝ)*(y-(-121/50))^0*((-1)-y)^4 +
        (151542065/304940172 : ℝ)*(y-(-121/50))^1*((-1)-y)^3 +
        (138266125/152470086 : ℝ)*(y-(-121/50))^2*((-1)-y)^2 +
        (40175000/76235043 : ℝ)*(y-(-121/50))^3*((-1)-y)^1 +
        (2312500/25411681 : ℝ)*(y-(-121/50))^4*((-1)-y)^0 := by positivity
    _ = _ := by simp only [fourBudget, if_true]; ring

private theorem pos6 (y : ℝ) (hl : 1 ≤ y) (hu : y ≤ 361/100) :
    0 ≤ fourBudget false ((7-y^2)/6) y 0 := by
  have ha : 0 ≤ y-(1) := by linarith
  have hb : 0 ≤ (361/100)-y := by linarith
  calc
    0 ≤ (5000000/4640470641 : ℝ)*(y-(1))^0*((361/100)-y)^4 +
        (113090000/4640470641 : ℝ)*(y-(1))^1*((361/100)-y)^3 +
        (63478900/1546823547 : ℝ)*(y-(1))^2*((361/100)-y)^2 +
        (24068729/4640470641 : ℝ)*(y-(1))^3*((361/100)-y)^1 +
        (49384081/37123765128 : ℝ)*(y-(1))^4*((361/100)-y)^0 := by positivity
    _ = _ := by simp only [fourBudget, if_false, Bool.false_eq_true]; ring

private theorem neg6 (y : ℝ) (hl : -361/100 ≤ y) (hu : y ≤ -31/10) :
    0 ≤ fourBudget false ((7-y^2)/6) y 1 := by
  have ha : 0 ≤ y-(-361/100) := by linarith
  have hb : 0 ≤ (-31/10)-y := by linarith
  calc
    0 ≤ (1631758817/54121608 : ℝ)*(y-(-361/100))^0*((-31/10)-y)^4 +
        (569864546/6765201 : ℝ)*(y-(-361/100))^1*((-31/10)-y)^3 +
        (534895205/6765201 : ℝ)*(y-(-361/100))^2*((-31/10)-y)^2 +
        (172398800/6765201 : ℝ)*(y-(-361/100))^3*((-31/10)-y)^1 +
        (3492250/6765201 : ℝ)*(y-(-361/100))^4*((-31/10)-y)^0 := by positivity
    _ = _ := by simp only [fourBudget, if_false, Bool.false_eq_true]; ring

theorem degree_six_or_seven_impossible_of_negative_interval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : Fintype.card ι = 16) (G : ι → ι → ℝ) (I : Identities 16 4 G) (i : ι) (m : Bool)
    (hneg : ∀ j, j ≠ i → H 4 G i j < 0 →
        (if m then -(121/50:ℝ) else -361/100) ≤ H 4 G i j ∧
        H 4 G i j ≤ (if m then (-1:ℝ) else -31/10))
    (hdeg : (∑ j ∈ Finset.univ.erase i, if H 4 G i j < 0 then (1:ℝ) else 0) =
      if m then 7 else 6) :
    False := by
  classical
  let T := Finset.univ.erase i
  let c := C 16 4 G i
  let y := H 4 G i
  let s (j : ι) := if y j < 0 then (1:ℝ) else 0
  have hpoint (j : ι) (hj : j ∈ T) : 0 ≤ fourBudget m (c j) (y j) (s j) := by
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have he := I.entrySq i j hji.symm
    change (y j)^2 = 4+3-4*(4+2)/4*c j at he
    have hc : c j = (7-(y j)^2)/6 := by linarith
    by_cases hn : y j < 0
    · rw [hc,show s j = 1 by simp [s,hn]]
      obtain ⟨hl,hu⟩ := hneg j hji hn
      cases m
      · exact neg6 _ hl hu
      · apply neg7
        · simp only [if_true] at hl
          change -(121/50:ℝ) ≤ y j at hl
          linarith
        · exact hu
    · rw [hc,show s j = 0 by simp [s,hn]]
      have hy : 0 ≤ y j := le_of_not_gt hn
      have hb := I.cBound i j
      change -1 ≤ c j ∧ c j ≤ 1 at hb
      have hlow : (1:ℝ)^2 ≤ (y j)^2 := by linarith [hb.2]
      have hhigh : (y j)^2 ≤ (361/100:ℝ)^2 := by linarith [hb.1]
      have hl := (sq_le_sq₀ (by norm_num) hy).mp hlow
      have hu := (sq_le_sq₀ hy (by norm_num)).mp hhigh
      cases m
      · exact pos6 _ hl hu
      · exact pos7 _ hl hu
  have ht : T.card = 15 := by
    simp [T, Finset.card_erase_of_mem, hN]
  have ⟨h1,h2,h3,h4⟩ := erased_row_moments G I i
  change (∑ j ∈ T, c j) = -1 at h1
  change (∑ j ∈ T, (c j)^2) = 16/2-1 at h2
  change (∑ j ∈ T, y j) = 16-(4+3) at h3
  change (∑ j ∈ T, c j*y j) = -(4+3) at h4
  change (∑ j ∈ T, s j) = if m then 7 else 6 at hdeg
  have hh := Finset.sum_nonneg hpoint
  cases m
  · simp only [fourBudget, Bool.false_eq_true, if_false] at hh hdeg
    simp_rw [show ∀ j, (c j)^2 / 2 = (1/2:ℝ)*(c j)^2 by intro j; ring,
      show ∀ j, y j / 20 = (1/20:ℝ)*y j by intro j; ring, mul_assoc (23/50:ℝ)] at hh
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      h1,h2,h3,h4,hdeg,Finset.sum_const,nsmul_eq_mul,ht] at hh
    norm_num at hh
  · simp only [fourBudget, if_true] at hh hdeg
    simp_rw [show ∀ j, y j / 10 = (1/10:ℝ)*y j by intro j; ring, mul_assoc (9/20:ℝ)] at hh
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      h1,h2,h3,h4,hdeg,Finset.sum_const,nsmul_eq_mul,ht] at hh
    norm_num at hh

end Sphere4Projection
end

-- Sphere4SmallPhase
section
open scoped BigOperators
namespace Sphere4SmallPhase

open Sphere4SmallLayers Sphere4SmallPacked Sphere4SmallTable
open Sphere4Small16 (D N W dual)
open Sphere4Projection Sphere4Angles
open Sphere4D7Core (binary)

variable {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

structure Setup (five : Bool) (ι ν : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype ν] [DecidableEq ν] where
  X : ι → ν → ℝ
  θ : ι → ℝ
  hN : (Fintype.card ι : ℝ)=N five
  U : ∀ j, ∑ a, (X j a)^2=1
  h1 : ∀ a, ∑ j, X j a=0
  h2 : ∀ a b, ∑ j, X j a*X j b=(N five/D five)*delta a b
  h3 : ∀ a b c, ∑ j, X j a*X j b*X j c=0
  h4 : ∀ a b c e, ∑ j, X j a*X j b*X j c*X j e =
      (N five/(D five*(D five+2)))*(delta a b*delta c e+delta a c*delta b e+delta a e*delta b c)
  phase : PhaseData (N five) (D five) X θ
  high : ι → Bool
  degree : ∀ i, (((Finset.univ : Finset ι).filter
    fun j => H (D five) (fun i j => dot (X i) (X j)) i j < 0).card : ℤ) = deg five (high i)

namespace Setup

variable {five : Bool} (S : Setup five ι ν)

noncomputable def G (i j : ι) : ℝ := dot (S.X i) (S.X j)
noncomputable def sign (i j : ι) : Bool := decide (H (D five) S.G i j < 0)
noncomputable def coord (i : ι) : ℝ := (radius five : ℝ)*S.θ i/Real.pi

def State (M : Rows) : Prop :=
  ∀ i k, i≠k → allowed five M (S.high i) (S.high k) (S.sign i k) (S.coord k-S.coord i)

theorem identities : Identities (N five) (D five) S.G :=
  project_of_paired_moments S.G S.hN (by cases five <;> norm_num [N,D]) (by cases five <;> norm_num [D])
    (paired_of_coordinate_moments S.X S.U S.h1 S.h2 S.h3 S.h4)

theorem sign_comm (i j : ι) : S.sign i j = S.sign j i := by
  unfold sign
  rw [S.identities.hSymm i j]

theorem angle_value (i j : ι) (h : i≠j) : gram five (S.sign i j) (S.coord j-S.coord i) = S.G i j := by
  have he : width five*(S.coord j-S.coord i) = S.θ j-S.θ i := by
    cases five <;> norm_num [width,coord,radius] <;> field_simp [Real.pi_ne_zero] <;> ring
  have hd : S.θ j-S.θ i= -(S.θ i-S.θ j) := by ring
  unfold gram
  rw [he,hd,Real.cos_neg]
  have r := point_from_phase S.identities S.phase
    (by cases five <;> norm_num [D]) i j h
  change S.G i j = ((if H (D five) S.G i j < 0 then -1 else 1) *
      Real.sqrt (D five+3-(4*(D five+2)/D five)*Real.cos (S.θ i-S.θ j))-1)/(D five+2) at r
  by_cases hneg : H (D five) S.G i j < 0
  · simpa only [sign,decide_eq_true hneg,if_true,if_pos hneg] using r.symm
  · simpa only [sign,decide_eq_false_iff_not.mpr hneg,Bool.false_eq_true,↓reduceIte,if_neg hneg] using r.symm

theorem exclude_cell (M : Rows) (c : Fin (radius five)) (wp wm : W) (ε cut : ℤ)
    (hε : 0<ε) (i k : ι) (hik : i≠k) (z : ℤ) (o : Bool)
    (cc : CellSound five M (S.high i) (S.high k) (S.sign i k) c wp wm ε cut)
    (old : S.State M)
    (inCell : let y := if o then -(S.coord k-S.coord i-(period five:ℝ)*(z:ℝ))
                 else S.coord k-S.coord i-(period five:ℝ)*(z:ℝ)
              (c.val:ℝ) ≤ y ∧ y ≤ (c.val:ℝ)+1) : False := by
  let used := ((Finset.univ : Finset ι).erase i).erase k
  let orient (x : ℝ) := if o then -x else x
  have ng (a : Bool) (x : ℝ) : gram five a (orient x) = gram five a x := by
    cases o <;> simp [orient,gram_neg]
  have na (u v a : Bool) (x : ℝ) (h : allowed five M u v a x) :
      allowed five M u v a (orient x) := by
    cases o
    · exact h
    · exact allowed_neg five M u v a x h
  have sub_shift (a : Bool) (x : ℝ) : gram five a (x-(period five:ℝ)*(z:ℝ)) = gram five a x := by
    simpa only [Int.cast_neg,mul_neg,sub_eq_add_neg] using gram_translate five a x (-z)
  have sa (u v a : Bool) (x : ℝ) (h : allowed five M u v a x) :
      allowed five M u v a (x-(period five:ℝ)*(z:ℝ)) := by
    simpa only [Int.cast_neg,mul_neg,sub_eq_add_neg] using allowed_translate five M u v a x (-z) h
  let d := orient (S.coord k-S.coord i-(period five:ℝ)*(z:ℝ))
  change (c.val:ℝ) ≤ d ∧ d ≤ (c.val:ℝ)+1 at inCell
  have one (j : ι) (hj : j∈used) :
      0 < dual five wp (S.G i j) (S.G k j) (S.G i k) (S.sign i j) (S.sign k j) (S.sign i k)
        (deg five (S.high i)) (deg five (S.high k)) ε cut ∧
      0 < dual five wm (S.G i j) (S.G k j) (S.G i k) (S.sign i j) (S.sign k j) (S.sign i k)
        (deg five (S.high i)) (deg five (S.high k)) (-ε) (cut+1) := by
    have hjk := (Finset.ne_of_mem_erase hj).symm
    have hji := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm
    let tx := orient (S.coord j-S.coord k)
    let ty := orient (S.coord j-S.coord i-(period five:ℝ)*(z:ℝ))
    have eq : ty-tx=d := by cases o <;> simp [tx,ty,d,orient] <;> ring
    have r := cc (S.high j) (S.sign i j) (S.sign k j) tx ty (na _ _ _ _ (old k j hjk))
      (na _ _ _ _ (sa _ _ _ _ (old i j hji))) (eq ▸ inCell.1) (eq ▸ inCell.2)
    rw [eq] at r
    dsimp only [tx,ty] at r
    simp only [d,ng,sub_shift,S.angle_value i j hji,S.angle_value k j hjk,S.angle_value i k hik] at r
    have norm (j : ι) : dot (S.X j) (S.X j)=1 := by simp only [dot,← pow_two,S.U]
    have hh := gram3_nonnegative (S.X i) (S.X k) (S.X j) (norm i) (norm k) (norm j)
    change 0 ≤ 1+2*S.G i k*S.G i j*S.G k j-(S.G i k)^2-(S.G i j)^2-(S.G k j)^2 at hh
    exact r (by unfold gramDet; linear_combination hh)
  apply Sphere4SmallDual.certificate_excludes_two_anchors five S.X S.hN S.U S.h1 S.h2 S.h3 S.h4
    i k hik wp wm (deg five (S.high i)) (deg five (S.high k)) cut ε hε
  · simpa [G,sign] using S.degree i
  · simpa [G,sign] using S.degree k
  · exact fun j hj => (one j hj).1
  · exact fun j hj => (one j hj).2

theorem start_state (M : Rows)
    (h : ∀ u v s (c : Fin (radius five)), binary (bits M u v s) c.val=1) : S.State M := by
  intro i k _
  exact allowed_full five M h _ _ _ _

theorem next_state (M M' : Rows) (h : StepSound five M M') (old : S.State M) : S.State M' := by
  have canonical (i k : ι) (hik : i≠k) (ord : S.high i=true→S.high k=true) :
      allowed five M' (S.high i) (S.high k) (S.sign i k) (S.coord k-S.coord i) := by
    obtain ⟨c,hc,z,o,l,u⟩ := old i k hik
    have e : binary (bits M' (S.high i) (S.high k) (S.sign i k)) c.val=0 ∨
        binary (bits M' (S.high i) (S.high k) (S.sign i k)) c.val=1 := by
      unfold binary; omega
    rcases e with e|e
    · obtain ⟨wp,wm,ε,cut,hε,cc⟩ := h _ _ _ c ord hc e
      exact (S.exclude_cell M c wp wm ε cut hε i k hik z o cc old ⟨l,u⟩).elim
    · exact ⟨c,e,z,o,l,u⟩
  intro i k hik
  by_cases h : S.high i=true→S.high k=true
  · exact canonical i k hik h
  · have h' : S.high k=true→S.high i=true := by
      intro _
      by_contra hn
      exact h (fun hi => False.elim (hn hi))
    have A := canonical k i hik.symm h'
    have B := allowed_neg five M' _ _ _ _ A
    rw [S.sign_comm k i,show -(S.coord i-S.coord k)=S.coord k-S.coord i by ring] at B
    exact (allowed_comm five M' _ _ _ _).mp B

end Setup
end Sphere4SmallPhase
end

-- Sphere4SmallHigh
section
open scoped BigOperators
namespace Sphere4SmallPhase

open Sphere4SmallLayers Sphere4SmallPacked Sphere4SmallTable
open Sphere4Small16 (D N W dual)
open Sphere4Projection Sphere4Angles
open Sphere4D7Core (binary)

variable {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

namespace Setup
variable {five : Bool} (S : Setup five ι ν)

theorem end_state_false (M : Rows) (state : S.State M)
    (h : ∀ i k s (c : Fin (radius five)), binary (bits M (S.high i) (S.high k) s) c.val = 0) : False := by
  have hl : (1 : ℝ) < (Fintype.card ι : ℝ) := by
    rw [S.hN]
    cases five <;> norm_num [N]
  have non : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by exact_mod_cast hl)
  obtain ⟨i,k,hik⟩ := exists_pair_ne ι
  obtain ⟨c,hc,-⟩ := state i k hik
  rw [h] at hc
  omega

theorem start_state_low (M : Rows) (hlow : ∀ i, S.high i=false)
    (h : ∀ s (c : Fin (radius five)), binary (bits M false false s) c.val=1) : S.State M := by
  let all : Rows := ⟨M.m000,M.m001,M.m000,M.m001,M.m000,M.m001⟩
  have hh : ∀ u v s (c : Fin (radius five)), binary (bits all u v s) c.val=1 := by
    intro u v s c
    cases u <;> cases v <;> cases s <;> first | exact h false c | exact h true c
  intro i k _
  rw [hlow i, hlow k]
  exact allowed_full five all hh false false (S.sign i k) (S.coord k-S.coord i)

end Setup

private theorem cos_cut : (191/1000 : ℝ) ≤ Real.cos (Real.pi/144*(63:ℝ)) := by
  have e : Real.pi/144*63 = Real.pi/2-Real.pi/16 := by ring
  rw [e,Real.cos_pi_div_two_sub]
  have hp : (0:ℝ)< Real.pi/16 := by positivity
  have h := Real.sin_gt_sub_cube hp
  have hl : (196/1000 : ℝ) < Real.pi/16 := by linarith [Real.pi_gt_d2]
  have hu : Real.pi/16 ≤ (197/1000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hc : (Real.pi/16)^3 ≤ (197/1000 : ℝ)^3 := by gcongr
  linarith only [h,hl,hc]

theorem high_excluded (S : Setup false ι ν) (M : Rows) (st : S.State M)
    (hcut : ∀ v (c : Fin 144), binary (bits M true v true) c.val=1 → c.val<63) :
    ∀ i, S.high i=false := by
  intro i
  by_contra hi
  have hi' : S.high i=true := by cases h : S.high i <;> simp_all
  have hNR : (Fintype.card ι:ℝ)=16 := S.hN
  have hNI : Fintype.card ι=16 := by exact_mod_cast hNR
  have Id : Identities 16 4 S.G := S.identities
  have hneg (j : ι) (hji : j≠i) (h : H 4 S.G i j<0) :
      -(121/50 : ℝ) ≤ H 4 S.G i j ∧ H 4 S.G i j ≤ -1 := by
    have hs : S.sign i j=true := decide_eq_true h
    obtain ⟨k,hk,z,o,left,right⟩ := st i j hji.symm
    rw [hi',hs] at hk
    have hkc := hcut (S.high j) k hk
    let d : ℝ := (period false : ℝ)
    let t : ℝ := if o then -(S.coord j-S.coord i-d*(z:ℝ)) else S.coord j-S.coord i-d*(z:ℝ)
    change (k.val:ℝ) ≤ t at left
    change t ≤ (k.val:ℝ)+1 at right
    have t0 : 0 ≤ t := (Nat.cast_nonneg _).trans left
    have ht : t ≤ 63 := by
      have hc : (k.val : ℝ) ≤ 62 := by exact_mod_cast (show k.val≤62 by omega)
      linarith
    have hc0 : 0 ≤ Real.pi/144*t := by positivity
    have hc1 : Real.pi/144*t ≤ Real.pi/144*63 :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    have hc2 : Real.pi/144*(63:ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
    have hc := cos_cut.trans (Real.antitoneOn_cos
      ⟨hc0,hc1.trans hc2⟩ ⟨by positivity,hc2⟩ hc1)
    have hg : gram false true t = S.G i j := by
      have hv := S.angle_value i j hji.symm
      rw [hs] at hv
      have he : gram false true (S.coord j-S.coord i-d*(z:ℝ)) =
          gram false true (S.coord j-S.coord i) := by
        simpa only [d,Int.cast_neg,mul_neg,sub_eq_add_neg] using gram_translate false true (S.coord j-S.coord i) (-z)
      cases o
      · exact he.trans hv
      · change gram false true (-(S.coord j-S.coord i-d*(z:ℝ))) = S.G i j
        rw [gram_neg,he,hv]
    have eH : H 4 S.G i j = -Real.sqrt (7-6*Real.cos (Real.pi/144*t)) := by
      unfold H
      rw [←hg]
      norm_num [gram,D,width,radius] <;> ring
    rw [eH]
    have hC := Real.cos_le_one (Real.pi/144*t)
    have hz : 0 ≤ 7-6*Real.cos (Real.pi/144*t) := by linarith
    have hsq := Real.sq_sqrt hz
    have h0 := Real.sqrt_nonneg (7-6*Real.cos (Real.pi/144*t))
    have htop : Real.sqrt (7-6*Real.cos (Real.pi/144*t)) ≤ 121/50 := by
      apply (sq_le_sq₀ h0 (by norm_num : 0≤(121/50:ℝ))).1
      rw [hsq]
      linarith only [hc]
    have hbot : 1 ≤ Real.sqrt (7-6*Real.cos (Real.pi/144*t)) := by
      apply (sq_le_sq₀ (by norm_num : 0≤(1:ℝ)) h0).1
      rw [hsq]
      linarith only [hC]
    exact ⟨by linarith only [htop],by linarith only [hbot]⟩
  have hdeg : (∑ j ∈ Finset.univ.erase i, if H 4 S.G i j<0 then (1:ℝ) else 0)=7 := by
    classical
    have hc : ((Finset.univ.filter fun j => H 4 S.G i j < 0).card : ℤ)=7 := by
      have hd := S.degree i
      change ((Finset.univ.filter fun j => H 4 S.G i j < 0).card : ℤ) = deg false (S.high i) at hd
      rw [hi'] at hd
      exact hd
    have htot : (∑ j, if H 4 S.G i j<0 then (1:ℝ) else 0)=7 := by
      simpa only [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] using
        (show ((Finset.univ.filter fun j => H 4 S.G i j < 0).card : ℝ)=7 by exact_mod_cast hc)
    have hdiag : H 4 S.G i i=7 := by
      simpa only [show (4:ℝ)+3=7 by norm_num] using Id.hDiag i
    have he := Finset.sum_erase_add _ (fun j => if H 4 S.G i j<0 then (1:ℝ) else 0) (Finset.mem_univ i)
    rw [hdiag,if_neg (by norm_num : ¬ (7:ℝ)<0),add_zero,htot] at he
    exact he
  exact Sphere4Projection.degree_six_or_seven_impossible_of_negative_interval
      hNI S.G Id i true hneg hdeg

end Sphere4SmallPhase
end

-- Sphere4Possible
section
namespace Sphere4Conclusion
open OMA.S_arxiv_2609_31689
def Possible (d : ℕ) := ∃ X : Finset (Fin d → ℝ),
  X.card = d * (d + 3) / 2 + 2 ∧ IsSphericalFourDesign X

end Sphere4Conclusion
end

-- Sphere4SmallSetupFinal
section
open scoped BigOperators
namespace Sphere4SmallSetupFinal

open Sphere4Projection Sphere4SmallPhase
open Sphere4Small16 (N D)
open Sphere4SmallPacked (deg)

theorem setup_of_possible (five : Bool)
    (hp : Sphere4Conclusion.Possible (if five then 5 else 4)) :
    ∃ X : Finset (Fin (if five then 5 else 4) → ℝ),
      Nonempty (Setup five X (Fin (if five then 5 else 4))) := by
  classical
  obtain ⟨X,hN,_,hNorm,h1,h2,h3,h4⟩ := hp
  have hd : 4 ≤ (if five then 5 else 4 : ℕ) := by cases five <;> decide
  have hdR : ((if five then 5 else 4 : ℕ) : ℝ) = D five := by cases five <;> norm_num [D]
  have hCR : (X.card : ℝ) = N five := by rw [hN]; cases five <;> norm_num [N]
  have hC : (Fintype.card X : ℝ) = N five := by rwa [Fintype.card_coe]
  have hm := project_of_finset X hd hN hNorm h1 h2 h3 h4
  obtain ⟨θ,hθ⟩ := phase_of_finset X hd hN hNorm h1 h2 h3 h4
  rw [hCR,hdR] at hm hθ
  let cnt (i : X) := ((Finset.univ : Finset X).filter
    fun j => H (D five) (fun a b : X => dot a.val b.val) i j < 0).card
  have hnum (i : X) : cnt i = (if five then 8 else 6) ∨ cnt i = (if five then 9 else 7) := by
    have hcx : Fintype.card X = (if five then 22 else 16) := by
      rw [Fintype.card_coe,hN]
      cases five <;> decide
    cases five
    · exact row_degree_four _ hcx hm i
    · exact row_degree_five _ hcx hm i
  let high (i : X) := decide (cnt i = (if five then 9 else 7))
  refine ⟨X,⟨⟨fun j => j.val,θ,hC,
    fun j => hNorm j.val j.property,?_,?_,?_,?_,hθ,high,?_⟩⟩⟩
  · exact fun a => (Finset.sum_coe_sort X (fun x => x a)).trans (h1 a)
  · intro a b
    exact (Finset.sum_coe_sort X (fun x => x a*x b)).trans (by rw [hCR,hdR] at h2; exact h2 a b)
  · exact fun a b c => (Finset.sum_coe_sort X (fun x => x a*x b*x c)).trans (h3 a b c)
  · intro a b c e
    exact (Finset.sum_coe_sort X (fun x => x a*x b*x c*x e)).trans (by rw [hCR,hdR] at h4; exact h4 a b c e)
  · intro i
    change (cnt i : ℤ) = deg _ (high i)
    rcases hnum i with lo|hi
    · cases five <;> simp [high,lo,deg]
    · cases five <;> simp [high,hi,deg]

end Sphere4SmallSetupFinal
end

-- Sphere4Rotate
section
namespace Sphere4Rotate

def Q : ℤ := 1000000000000000000000000
structure IB where
  l : ℤ
  u : ℤ
deriving DecidableEq

def IB.valid (B : IB) (x : ℝ) : Prop :=
  (B.l : ℝ)/(Q : ℝ) ≤ x ∧ x ≤ (B.u : ℝ)/(Q : ℝ)

def add (a b : IB) : IB := ⟨a.l+b.l,a.u+b.u⟩
def neg (a : IB) : IB := ⟨-a.u,-a.l⟩
def sub (a b : IB) : IB := add a (neg b)
def mul (a b : IB) : IB :=
  ⟨min (min (a.l*b.l) (a.l*b.u)) (min (a.u*b.l) (a.u*b.u)) / Q,
    -(-max (max (a.l*b.l) (a.l*b.u)) (max (a.u*b.l) (a.u*b.u)) / Q)⟩

private theorem q0 : (0 : ℤ)< Q := by decide
private theorem qR : (0 : ℝ)<(Q:ℝ) := by exact_mod_cast q0

theorem floor_le (a : ℤ) : (((a/Q : ℤ) : ℝ)) ≤ (a : ℝ)/(Q:ℝ) := by
  apply (le_div_iff₀ qR).2
  exact_mod_cast Int.ediv_mul_le a (ne_of_gt q0)

theorem le_ceil (a : ℤ) : (a : ℝ)/(Q:ℝ) ≤ ((-(-a/Q):ℤ):ℝ) := by
  have h := floor_le (-a)
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

theorem add_ok {a b : IB} {x y : ℝ} (ha : a.valid x) (hb : b.valid y) :
    (add a b).valid (x+y) := by
  dsimp [IB.valid,add] at *
  push_cast
  simp only [add_div]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem neg_ok {a : IB} {x : ℝ} (ha : a.valid x) : (neg a).valid (-x) := by
  dsimp [IB.valid,neg] at *
  push_cast
  simp only [neg_div]
  exact ⟨neg_le_neg ha.2,neg_le_neg ha.1⟩

theorem sub_ok {a b : IB} {x y : ℝ} (ha : a.valid x) (hb : b.valid y) :
    (sub a b).valid (x-y) := by
  simpa only [sub,sub_eq_add_neg] using add_ok ha (neg_ok hb)

private theorem product_bounds {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
      x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have lower (u : ℝ) : min (u*c) (u*d) ≤ u*y := by
    by_cases h : 0 ≤ u
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge h))
  have upper (u : ℝ) : u*y ≤ max (u*c) (u*d) := by
    by_cases h : 0 ≤ u
    · exact (mul_le_mul_of_nonneg_left hy.2 h).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge h)).trans (le_max_left _ _)
  by_cases h : 0 ≤ y
  · exact ⟨(min_le_left _ _).trans ((lower a).trans (mul_le_mul_of_nonneg_right hx.1 h)),
      (mul_le_mul_of_nonneg_right hx.2 h).trans ((upper b).trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans ((lower b).trans (mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge h))),
      (mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge h)).trans ((upper a).trans (le_max_left _ _))⟩

theorem mul_ok {a b : IB} {x y : ℝ} (ha : a.valid x) (hb : b.valid y) :
    (mul a b).valid (x*y) := by
  let l := min (min (a.l*b.l) (a.l*b.u)) (min (a.u*b.l) (a.u*b.u))
  let u := max (max (a.l*b.l) (a.l*b.u)) (max (a.u*b.l) (a.u*b.u))
  have hx : (a.l : ℝ)≤(Q:ℝ)*x ∧ (Q:ℝ)*x≤(a.u : ℝ) := by
    constructor
    · have h := (div_le_iff₀ qR).1 ha.1
      linarith only [h]
    · have h := (le_div_iff₀ qR).1 ha.2
      linarith only [h]
  have hy : (b.l : ℝ)≤(Q:ℝ)*y ∧ (Q:ℝ)*y≤(b.u : ℝ) := by
    constructor
    · have h := (div_le_iff₀ qR).1 hb.1
      linarith only [h]
    · have h := (le_div_iff₀ qR).1 hb.2
      linarith only [h]
  obtain ⟨hL,hU⟩ := product_bounds hx hy
  have hL' : (l:ℝ) ≤ ((Q:ℝ)*x)*((Q:ℝ)*y) := by
    simpa only [l,Int.cast_min,Int.cast_mul] using hL
  have hU' : ((Q:ℝ)*x)*((Q:ℝ)*y) ≤ (u:ℝ) := by
    simpa only [u,Int.cast_max,Int.cast_mul] using hU
  change (((l/Q : ℤ):ℝ))/(Q:ℝ) ≤ x*y ∧ x*y ≤ (((-(-u/Q):ℤ):ℝ))/(Q:ℝ)
  constructor
  · apply (div_le_iff₀ qR).2
    apply (floor_le l).trans
    apply (div_le_iff₀ qR).2
    rw [show x*y*(Q:ℝ)*(Q:ℝ)=((Q:ℝ)*x)*((Q:ℝ)*y) by ring]
    exact hL'
  · apply (le_div_iff₀ qR).2
    refine le_trans ?_ (le_ceil u)
    apply (le_div_iff₀ qR).2
    rw [show x*y*(Q:ℝ)*(Q:ℝ)=((Q:ℝ)*x)*((Q:ℝ)*y) by ring]
    exact hU'

def rotateStep (C S : IB) (z : IB×IB) : IB×IB :=
    (sub (mul z.1 C) (mul z.2 S),add (mul z.2 C) (mul z.1 S))

def rotateInit : IB×IB := (⟨Q,Q⟩,⟨0,0⟩)

def rotateFor (C S : IB) : ℕ → IB×IB
  | 0 => rotateInit
  | n+1 => rotateStep C S (rotateFor C S n)

theorem rotateInit_correct : rotateInit.1.valid (Real.cos 0) ∧ rotateInit.2.valid (Real.sin 0) := by
  norm_num [rotateInit,IB.valid,Q]

theorem rotateStep_correct {C S : IB} {z : IB×IB} {δ θ : ℝ}
    (hc : C.valid (Real.cos δ)) (hs : S.valid (Real.sin δ))
    (pc : z.1.valid (Real.cos θ)) (ps : z.2.valid (Real.sin θ)) :
    (rotateStep C S z).1.valid (Real.cos (θ+δ)) ∧
      (rotateStep C S z).2.valid (Real.sin (θ+δ)) := by
  rw [Real.cos_add,Real.sin_add]
  exact ⟨sub_ok (mul_ok pc hc) (mul_ok ps hs),add_ok (mul_ok ps hc) (mul_ok pc hs)⟩

theorem rotateFor_correct {C S : IB} {δ : ℝ}
    (hc : C.valid (Real.cos δ)) (hs : S.valid (Real.sin δ)) (n : ℕ) :
    (rotateFor C S n).1.valid (Real.cos (n*δ)) ∧ (rotateFor C S n).2.valid (Real.sin (n*δ)) := by
  induction n with
  | zero => simpa [rotateFor] using rotateInit_correct
  | succ n ih =>
    have h : ((n+1:ℕ):ℝ)*δ=(n:ℝ)*δ+δ := by push_cast; ring
    simpa only [rotateFor,h] using rotateStep_correct hc hs ih.1 ih.2

end Sphere4Rotate
end

-- Sphere4PowerCore
section
namespace Sphere4D7PowerTable
open Sphere4Rotate

def valueQ : ℕ := 1000000000000

def translate (a b : ℤ) : IB := ⟨a*Q/b,-(-(a*Q)/b)⟩

def root (a : IB) : IB :=
  ⟨(Nat.sqrt (Int.toNat (a.l*Q)):ℤ), (Nat.sqrt (Int.toNat (a.u*Q)):ℤ)+1⟩

def rootOK (a : IB) : Prop :=
  0 ≤ (root a).l ∧ 0 ≤ (root a).u ∧ (root a).l^2 ≤ a.l*Q ∧ a.u*Q ≤ (root a).u^2

instance (a : IB) : Decidable (rootOK a) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def pw (a : IB) : ℕ → IB
  | 0 => translate 1 1
  | n+1 => mul (pw a n) a

theorem translate_ok (a b : ℤ) (hb : 0< b) :
    (translate a b).valid ((a:ℝ)/(b:ℝ)) := by
  have hbR : (0:ℝ)<(b:ℝ) := Int.cast_pos.mpr hb
  have hQR : (0:ℝ)<(Q:ℝ) := Int.cast_pos.mpr (by decide : 0< Q)
  have down (n : ℤ) : ((n/b:ℤ):ℝ) ≤ (n:ℝ)/(b:ℝ) := by
    apply (le_div_iff₀ hbR).2
    exact_mod_cast Int.ediv_mul_le n (ne_of_gt hb)
  let n := a*Q
  have hd : (n : ℝ)/(b:ℝ)=((a:ℝ)/(b:ℝ))*(Q:ℝ) := by
    rw [div_mul_eq_mul_div]
    simp only [n,Int.cast_mul]
  change (((n/b:ℤ):ℝ))/(Q:ℝ) ≤ (a:ℝ)/(b:ℝ) ∧
    (a:ℝ)/(b:ℝ) ≤ (((-(-n/b):ℤ):ℝ))/(Q:ℝ)
  constructor
  · apply (div_le_iff₀ hQR).2
    rw [←hd]
    exact down n
  · apply (le_div_iff₀ hQR).2
    rw [←hd]
    have hh := neg_le_neg (down (-n))
    simpa only [Int.cast_neg,neg_div,neg_neg] using hh

theorem root_ok {a : IB} {x : ℝ} (ha : a.valid x) (h : rootOK a) :
    (root a).valid (Real.sqrt x) := by
  have hQR : (0:ℝ)<(Q:ℝ) := by norm_num [Q]
  have hl : (0:ℝ) ≤ ((root a).l :ℝ) := by exact_mod_cast h.1
  have hu : (0:ℝ) ≤ ((root a).u :ℝ) := by exact_mod_cast h.2.1
  have hlSq : (((root a).l :ℝ))^2 ≤ (a.l:ℝ)*(Q:ℝ) := by exact_mod_cast h.2.2.1
  have huSq : (a.u :ℝ)*(Q:ℝ) ≤ (((root a).u :ℝ))^2 := by exact_mod_cast h.2.2.2
  have le₁ : ((((root a).l :ℝ))/(Q:ℝ))^2 ≤ x := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hQR)).2
    have h₁ := (div_le_iff₀ hQR).1 ha.1
    have h₂ := mul_le_mul_of_nonneg_right h₁ hQR.le
    nlinarith only [hlSq,h₂]
  have le₂ : x ≤ ((((root a).u :ℝ))/(Q:ℝ))^2 := by
    rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos hQR)).2
    have h₁ := (le_div_iff₀ hQR).1 ha.2
    have h₂ := mul_le_mul_of_nonneg_right h₁ hQR.le
    nlinarith only [huSq,h₂]
  have hx : 0≤ x := (sq_nonneg _).trans le₁
  have hs := Real.sq_sqrt hx
  exact ⟨(sq_le_sq₀ (div_nonneg hl hQR.le) (Real.sqrt_nonneg _)).mp (by rw [hs]; exact le₁),
    (sq_le_sq₀ (Real.sqrt_nonneg _) (div_nonneg hu hQR.le)).mp (by rw [hs]; exact le₂)⟩

theorem power_ok {a : IB} {x : ℝ} (h : a.valid x) (n : ℕ) :
    (pw a n).valid (x^n) := by
  induction n with
  | zero => simpa [pw] using translate_ok 1 1 (by decide)
  | succ n ih => exact (by simpa only [pw,pow_succ] using mul_ok ih h)

end Sphere4D7PowerTable
end

-- Sphere4SmallRotate
section
namespace Sphere4SmallRotate
open Sphere4Rotate Sphere4D7PowerTable

def full (a : ℤ) : IB := translate a 1
def half : IB := translate 1 2

def HalfInput (a : IB) : IB := mul half (add (full 1) a)
def halfAngle (a : IB) : IB := root (HalfInput a)
def SineInput (a : IB) : IB := sub (full 1) (mul a a)
def sine_from_cos (a : IB) : IB := root (SineInput a)

private theorem half_valid {x : ℝ} (h₀ : -Real.pi≤ x) (h₁ : x≤ Real.pi)
    {a : IB} (hc : a.valid (Real.cos x)) (hr : rootOK (HalfInput a)) :
    (halfAngle a).valid (Real.cos (x/2)) := by
  have h := root_ok (mul_ok (translate_ok 1 2 (by decide)) (add_ok (translate_ok 1 1 (by decide)) hc)) hr
  rw [Real.cos_half h₀ h₁]
  have hh : (1+Real.cos x)/2 = (1/2:ℝ)*(1+Real.cos x) := by ring
  rw [hh]
  simpa only [halfAngle,HalfInput,half,full,Int.cast_ofNat,Int.cast_one,div_one] using h

private theorem sine_valid {x : ℝ} (h₀ : 0≤ x) (h₁ : x≤ Real.pi)
    {a : IB} (hc : a.valid (Real.cos x)) (hr : rootOK (SineInput a)) :
    (sine_from_cos a).valid (Real.sin x) := by
  have h := root_ok (sub_ok (translate_ok 1 1 (by decide)) (mul_ok hc hc)) hr
  rw [Real.sin_eq_sqrt_one_sub_cos_sq h₀ h₁]
  simpa only [sine_from_cos,SineInput,full,pow_two,Int.cast_one,div_one] using h

noncomputable def cubic (x : ℝ) : ℝ := 4*x^3-3*x

private theorem cubic_inc (a b : ℝ) (ha : 4/5≤ a) (hb : 4/5≤ b) (h : a< b) :
    cubic a< cubic b := by
  have ha0 : 0≤ a := by linarith
  have hb0 : 0≤ b := by linarith
  have h₁ := (sq_le_sq₀ (by norm_num : 0≤(4/5:ℝ)) ha0).2 ha
  have h₂ := (sq_le_sq₀ (by norm_num : 0≤(4/5:ℝ)) hb0).2 hb
  have h₃ := mul_le_mul ha hb (by norm_num : 0≤(4/5:ℝ)) ha0
  have hcoef : 0<4*(a^2+a*b+b^2)-3 := by linarith only [h₁,h₂,h₃]
  have hf := mul_pos (sub_pos.mpr h) hcoef
  unfold cubic
  nlinarith only [hf]

private theorem triple_inv {x : ℝ} {b t : IB}
    (hc : 4/5≤ Real.cos x) (ht : t.valid (Real.cos (3*x)))
    (hL0 : 4*Q≤5*b.l) (hU0 : 4*Q≤5*b.u)
    (hL : 4*b.l^3-3*b.l*Q^2≤ t.l*Q^2)
    (hU : t.u*Q^2≤4*b.u^3-3*b.u*Q^2) :
    b.valid (Real.cos x) := by
  have hp : (0:ℝ)<(Q:ℝ) := Int.cast_pos.mpr (by decide : 0< Q)
  have hL0' : (4:ℝ)*(Q:ℝ)≤5*(b.l:ℝ) := by exact_mod_cast hL0
  have hU0' : (4:ℝ)*(Q:ℝ)≤5*(b.u:ℝ) := by exact_mod_cast hU0
  have bl : (4/5:ℝ)≤(b.l:ℝ)/(Q:ℝ) := (le_div_iff₀ hp).mpr (by linarith)
  have bu : (4/5:ℝ)≤(b.u:ℝ)/(Q:ℝ) := (le_div_iff₀ hp).mpr (by linarith)
  have H : cubic (Real.cos x)=Real.cos (3*x) := by rw [Real.cos_three_mul]; rfl
  have lo : cubic ((b.l:ℝ)/(Q:ℝ))≤(t.l:ℝ)/(Q:ℝ) := by
    have hR : (4:ℝ)*(b.l:ℝ)^3-3*(b.l:ℝ)*(Q:ℝ)^2≤(t.l:ℝ)*(Q:ℝ)^2 := by exact_mod_cast hL
    unfold cubic
    field_simp [hp.ne']
    nlinarith only [hR]
  have hi : (t.u:ℝ)/(Q:ℝ)≤ cubic ((b.u:ℝ)/(Q:ℝ)) := by
    have hR : (t.u:ℝ)*(Q:ℝ)^2≤(4:ℝ)*(b.u:ℝ)^3-3*(b.u:ℝ)*(Q:ℝ)^2 := by exact_mod_cast hU
    unfold cubic
    field_simp [hp.ne']
    nlinarith only [hR]
  constructor
  · by_contra! h
    exact (not_lt_of_ge (lo.trans (ht.1.trans_eq H.symm))) (cubic_inc _ _ hc bl h)
  · by_contra! h
    exact (not_lt_of_ge ((H.le.trans ht.2).trans hi)) (cubic_inc _ _ bu hc h)

private theorem cosine_low (m : ℝ) (hm : 6≤ m) : 4/5≤ Real.cos (Real.pi/m) := by
  have hm0 : 0< m := by linarith
  have h : Real.cos (Real.pi/6)≤ Real.cos (Real.pi/m) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm
  rw [Real.cos_pi_div_six] at h
  apply le_trans _ h
  have H : (8/5:ℝ)≤ Real.sqrt 3 := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  linarith only [H]

def B9 : IB := ⟨939692620785908384053909,939692620785908384054310⟩
def C144 : IB := halfAngle (halfAngle (halfAngle (halfAngle B9)))

theorem cos9_ok : B9.valid (Real.cos (Real.pi/9)) := by
  apply triple_inv (cosine_low 9 (by norm_num)) (t := half)
  · rw [show 3*(Real.pi/9)=Real.pi/3 by ring,Real.cos_pi_div_three]
    simpa only [half,Int.cast_ofNat,Int.cast_one] using translate_ok 1 2 (by decide)
  all_goals decide +kernel

theorem cos144_ok : C144.valid (Real.cos (Real.pi/144)) := by
  have step (m : ℝ) (hm : 1≤ m) {b : IB} (hb : b.valid (Real.cos (Real.pi/m)))
      (hr : rootOK (HalfInput b)) : (halfAngle b).valid (Real.cos (Real.pi/(2*m))) := by
    rw [show Real.pi/(2*m)=(Real.pi/m)/2 by ring]
    apply half_valid _ _ hb hr
    · have hm0 : 0< m := by linarith
      have hn : 0≤ Real.pi/m := by positivity
      linarith [Real.pi_pos]
    · apply (div_le_iff₀ (show 0< m by linarith)).2
      nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hm)]
  have h18 := step 9 (by norm_num) cos9_ok (by decide +kernel)
  norm_num only [Nat.cast_ofNat, show (2*9:ℝ)=18 by norm_num] at h18
  have h36 := step 18 (by norm_num) h18 (by decide +kernel)
  norm_num only [Nat.cast_ofNat, show (2*18:ℝ)=36 by norm_num] at h36
  have h72 := step 36 (by norm_num) h36 (by decide +kernel)
  norm_num only [Nat.cast_ofNat, show (2*36:ℝ)=72 by norm_num] at h72
  have h144 := step 72 (by norm_num) h72 (by decide +kernel)
  norm_num only [Nat.cast_ofNat, show (2*72:ℝ)=144 by norm_num] at h144
  exact h144

def C5 : IB := mul (translate 1 4) (add (full 1) (root (full 5)))
def S5 : IB := sine_from_cos C5
def C6 : IB := mul half (root (full 3))
def C30 : IB := add (mul C5 C6) (mul S5 half)
def C90 : IB := ⟨999390827019095730006043,999390827019095730006444⟩

theorem cos5_ok : C5.valid (Real.cos (Real.pi/5)) := by
  have hroot := root_ok (translate_ok 5 1 (by decide)) (by decide +kernel)
  have hb := mul_ok (translate_ok 1 4 (by decide)) (add_ok (translate_ok 1 1 (by decide)) hroot)
  rw [Real.cos_pi_div_five,show (1+Real.sqrt 5)/4=(1/4:ℝ)*(1+Real.sqrt 5) by ring]
  simpa only [C5,full,Int.cast_ofNat,Int.cast_one,div_one] using hb

theorem sin5_ok : S5.valid (Real.sin (Real.pi/5)) :=
  sine_valid (by positivity) (by linarith [Real.pi_pos]) cos5_ok (by decide +kernel)

theorem cos6_ok : C6.valid (Real.cos (Real.pi/6)) := by
  have hroot := root_ok (translate_ok 3 1 (by decide)) (by decide +kernel)
  have hb := mul_ok (translate_ok 1 2 (by decide)) hroot
  rw [Real.cos_pi_div_six,show Real.sqrt 3/2=(1/2:ℝ)*Real.sqrt 3 by ring]
  simpa only [C6,half,full,Int.cast_ofNat,Int.cast_one,div_one] using hb

theorem cos30_ok : C30.valid (Real.cos (Real.pi/30)) := by
  have hhalf : half.valid (Real.sin (Real.pi/6)) := by
    rw [Real.sin_pi_div_six]
    simpa only [half,Int.cast_ofNat,Int.cast_one] using translate_ok 1 2 (by decide)
  rw [show Real.pi/30=Real.pi/5-Real.pi/6 by ring,Real.cos_sub]
  exact add_ok (mul_ok cos5_ok cos6_ok) (mul_ok sin5_ok hhalf)

theorem cos90_ok : C90.valid (Real.cos (Real.pi/90)) := by
  apply triple_inv (cosine_low 90 (by norm_num)) (t := C30)
  · rw [show 3*(Real.pi/90)=Real.pi/30 by ring]; exact cos30_ok
  all_goals decide +kernel

noncomputable def smallδ (five : Bool) : ℝ := Real.pi/(Sphere4SmallTable.radius five : ℝ)
def baseCos (five : Bool) : IB := if five then C90 else C144
def baseSin (five : Bool) : IB := sine_from_cos (baseCos five)

theorem baseCos_ok (five : Bool) : (baseCos five).valid (Real.cos (smallδ five)) := by
  cases five
  · exact cos144_ok
  · exact cos90_ok

theorem baseSin_ok (five : Bool) : (baseSin five).valid (Real.sin (smallδ five)) := by
  cases five
  · apply sine_valid _ _ (baseCos_ok false) (by decide +kernel)
    · norm_num [smallδ,Sphere4SmallTable.radius]; positivity
    · norm_num [smallδ,Sphere4SmallTable.radius]; linarith [Real.pi_pos]
  · apply sine_valid _ _ (baseCos_ok true) (by decide +kernel)
    · norm_num [smallδ,Sphere4SmallTable.radius]; positivity
    · norm_num [smallδ,Sphere4SmallTable.radius]; linarith [Real.pi_pos]

theorem rotateSmall (five : Bool) (h : ℕ) :
    (rotateFor (baseCos five) (baseSin five) h).1.valid (Real.cos (h*smallδ five)) ∧
    (rotateFor (baseCos five) (baseSin five) h).2.valid (Real.sin (h*smallδ five)) :=
  rotateFor_correct (baseCos_ok five) (baseSin_ok five) h

end Sphere4SmallRotate
end

-- Sphere4SmallPowerTable
section
namespace Sphere4SmallPowerTable
open Sphere4Rotate Sphere4SmallRotate Sphere4D7PowerTable

def bigD (five : Bool) : ℤ := if five then 8 else 7
def alphaN (five : Bool) : ℤ := if five then 28 else 6
def alphaD (five : Bool) : ℤ := if five then 5 else 1
def bigB (five : Bool) : ℤ := if five then 7 else 6

def radI (five : Bool) (c : IB) : IB :=
  sub (full (bigD five)) (mul (translate (alphaN five) (alphaD five)) c)

def magI (five s : Bool) (c : IB) : IB :=
  mul (translate 1 (bigB five)) (add (root (radI five c)) (full (if s then 1 else -1)))

noncomputable def rad (five : Bool) (c : ℝ) : ℝ :=
  (bigD five:ℝ)-(alphaN five:ℝ)/(alphaD five:ℝ)*c

noncomputable def g (five s : Bool) (c : ℝ) : ℝ :=
  ((if s then -1 else (1:ℝ))*Real.sqrt (rad five c)-1)/(bigB five:ℝ)

private lemma root_ge_one (five : Bool) {c : ℝ} (hc : c≤1) :
    1≤ Real.sqrt (rad five c) := by
  have h : 1≤ rad five c := by
    cases five <;> norm_num [rad,bigD,alphaN,alphaD] <;> linarith only [hc]
  simpa using Real.sqrt_le_sqrt h

theorem g_sign (five s : Bool) {c : ℝ} (hc : c≤1) :
    g five s c=(if s then -1 else (1:ℝ))*|g five s c| := by
  have hb : (0:ℝ)<(bigB five:ℝ) := by cases five <;> norm_num [bigB]
  have H := root_ge_one five hc
  cases s
  · have h : 0≤ g five false c := by
      unfold g
      simp only [Bool.false_eq_true,if_false,one_mul]
      exact div_nonneg (sub_nonneg.mpr H) hb.le
    simp [abs_of_nonneg h]
  · have h : g five true c≤0 := by
      unfold g
      simp only [if_true,neg_one_mul]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith only [H]) hb.le
    simp [abs_of_nonpos h]

theorem magI_ok (five s : Bool) {a : IB} {c : ℝ} (ha : a.valid c) (hc : c≤1)
    (hr : rootOK (radI five a)) : (magI five s a).valid |g five s c| := by
  have hbI : 0< bigB five := by cases five <;> decide
  have hb : (0:ℝ)<(bigB five:ℝ) := by exact_mod_cast hbI
  have hd : 0< alphaD five := by cases five <;> decide
  have hR := sub_ok (translate_ok (bigD five) 1 (by decide))
    (mul_ok (translate_ok (alphaN five) (alphaD five) hd) ha)
  have hroot := root_ok hR hr
  have hj := mul_ok (translate_ok 1 (bigB five) hbI)
    (add_ok hroot (translate_ok (if s then 1 else -1) 1 (by decide)))
  have H := root_ge_one five hc
  cases s
  · have h : 0≤ g five false c := by
      unfold g
      simp only [Bool.false_eq_true,if_false,one_mul]
      exact div_nonneg (sub_nonneg.mpr H) hb.le
    rw [abs_of_nonneg h]
    unfold g
    simp only [Bool.false_eq_true,if_false,one_mul]
    have e : (Real.sqrt (rad five c)-1)/(bigB five:ℝ) =
        (1/(bigB five:ℝ))*(Real.sqrt (rad five c)+ -1) := by ring
    rw [e]
    simpa only [rad,magI,radI,full,Int.cast_one,Int.cast_neg,div_one,Bool.false_eq_true,if_false] using hj
  · have h : g five true c≤0 := by
      unfold g
      simp only [if_true,neg_one_mul]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith only [H]) hb.le
    rw [abs_of_nonpos h]
    unfold g
    simp only [if_true,neg_one_mul]
    have e : -((-Real.sqrt (rad five c)-1)/(bigB five:ℝ)) =
        (1/(bigB five:ℝ))*(Real.sqrt (rad five c)+1) := by ring
    rw [e]
    simpa only [rad,magI,radI,full,Int.cast_one,div_one,if_true] using hj

def numeric (F : Bool → Bool → ℕ → ℕ → ℕ) (W : Bool → ℕ → IB×IB)
    (five s : Bool) (h i : ℕ) : Prop :=
  let b := pw (magI five s (W five h).1) i
  rootOK (radI five (W five h).1) ∧
    (F five s h i : ℤ)*1000000000000-2*1000000000000≤ b.l ∧
    b.u≤(F five s h i : ℤ)*1000000000000+2*1000000000000 ∧ F five s h i≤ valueQ ∧
    (i=0→F five s h i=valueQ)

instance (F : Bool → Bool → ℕ → ℕ → ℕ) (W : Bool → ℕ → IB×IB) (five s : Bool) (h i : ℕ) :
  Decidable (numeric F W five s h i) := inferInstanceAs (Decidable (_∧_∧_∧_∧_))

private theorem error_from_scaled_bounds (p q f e v l u : ℝ)
    (hp : 0< p) (hq : 0< q)
    (hl : p*(f-e)≤ l) (hu : u≤ p*(f+e))
    (hv₀ : l/(p*q)≤ v) (hv₁ : v≤ u/(p*q)) :
    |f/q-v|≤ e/q := by
  have hP := mul_pos hp hq
  have el : (p*(f-e))/(p*q)=(f-e)/q := by field_simp
  have eu : (p*(f+e))/(p*q)=(f+e)/q := by field_simp
  have cl := (div_le_div_of_nonneg_right hl hP.le).trans hv₀
  have cu := hv₁.trans (div_le_div_of_nonneg_right hu hP.le)
  rw [el,sub_div] at cl
  rw [eu,add_div] at cu
  exact abs_le.mpr ⟨by linarith only [cu],by linarith only [cl]⟩

theorem numeric_error (F : Bool → Bool → ℕ → ℕ → ℕ) (W : Bool → ℕ → IB×IB)
    (five s : Bool) (h i : ℕ) (w : (W five h).1.valid (Real.cos (h*smallδ five)))
    (hv : numeric F W five s h i) :
    |(F five s h i : ℝ)/(valueQ:ℝ) - |g five s (Real.cos (h*smallδ five))|^i|≤2/(valueQ:ℝ)
      ∧ F five s h i≤ valueQ ∧ (i=0→F five s h i=valueQ) := by
  let B := pw (magI five s (W five h).1) i
  obtain ⟨hr,hl,hu,hF,hZ⟩ := hv
  have vb : B.valid (|g five s (Real.cos (h*smallδ five))|^i) :=
    power_ok (magI_ok five s w (Real.cos_le_one _) hr) i
  let p : ℝ := 1000000000000
  let q : ℝ := valueQ
  let f : ℝ := F five s h i
  have hl' : f*p - 2*p ≤ (B.l:ℝ) := by
    have h := (Int.cast_le (R := ℝ)).2 hl
    simpa only [p,f,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using h
  have hu' : (B.u:ℝ) ≤ f*p + 2*p := by
    have h := (Int.cast_le (R := ℝ)).2 hu
    simpa only [p,f,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using h
  have hpp : 0< p := by norm_num [p]
  have hqq : 0< q := by norm_num [q,valueQ]
  have hQ : (Q:ℝ)=p*q := by norm_num [Q,p,q,valueQ]
  have ha : p*(f-2)≤(B.l:ℝ) := by
    rw [mul_sub,mul_comm p f,mul_comm p (2:ℝ)]; exact hl'
  have hb : (B.u:ℝ)≤ p*(f+2) := by
    rw [mul_add,mul_comm p f,mul_comm p (2:ℝ)]; exact hu'
  have hlv := vb.1
  have huv := vb.2
  rw [hQ] at hlv huv
  exact ⟨error_from_scaled_bounds p q f 2 _ _ _ hpp hqq ha hb hlv huv,hF,hZ⟩

theorem signed_error (F : ℕ) (five s : Bool) (i : ℕ) (c : ℝ) (hc : c≤1)
    (h : |(F : ℝ)/(valueQ : ℝ) - |g five s c|^i| ≤ 2/(valueQ:ℝ)) :
    |((if s then -1 else (1:ℝ))^i)*(F:ℝ) - (valueQ:ℝ)*(g five s c)^i| ≤ 2 := by
  let η : ℝ := if s then -1 else 1
  let V := |g five s c|^i
  have hQ : (0:ℝ)<(valueQ:ℝ) := by norm_num [valueQ]
  have hη : |η|=1 := by cases s <;> norm_num [η]
  have hV : |(F:ℝ) - (valueQ:ℝ)*V| ≤ 2 := by
    have he : (F:ℝ)-(valueQ:ℝ)*V=((F:ℝ)/(valueQ:ℝ)-V)*(valueQ:ℝ) := by field_simp
    rw [he,abs_mul,abs_of_pos hQ]
    exact (le_div_iff₀ hQ).mp h
  have hz : (g five s c)^i=η^i*V := by
    calc
      _ = (η*|g five s c|)^i := congrArg (fun x : ℝ => x^i) (g_sign five s hc)
      _ = _ := by rw [mul_pow]
  change |η^i*(F:ℝ)-(valueQ:ℝ)*(g five s c)^i| ≤ 2
  rw [hz,show η^i*(F:ℝ)-(valueQ:ℝ)*(η^i*V)=η^i*((F:ℝ)-(valueQ:ℝ)*V) by ring,
    abs_mul,abs_pow,hη,one_pow,one_mul]
  exact hV

end Sphere4SmallPowerTable
end

-- Sphere4SmallRotationData
section
namespace Sphere4SmallRotationData
open Sphere4Rotate Sphere4D7PowerTable Sphere4SmallRotate
def P40 : ℕ := 0x27b396ce2c0cbedf6231d27b12bad83238f7a8bf5027ad24203b434992a173f27a780a404294b34dc30227a041e8be6daa8a6d8ae279768d06615515223b70278cf66ef7092c9c6d5bc2780ec0a4b75cba16969d27734b19f417868e0737a276415470a7803aac5d7d27534c6bfd22ae2d494872740f29455d66e46bb7cc272d09fc79bbad7cd672c2717951163a66cfbab96727009670586ced3c0680926e810e6955c1eff0603f26ce0770f8d3cd24b729526b27d3ba5152532c5e7b269575a19d4ef963808902676f42c5cf3cab666b5c2656fc9369665ba4692ad263592bbde0a3cb5260ce2612bab7f2c6732a4b06125ee78c67d0907358851225c8d1526b5af29f0ab2c25a1c8f23b94925162894257964676bc364d76ac59254fa89de5d28564c051425249aab6607f66d7d72024f83fcedc69700a4bbeb24ca9d6fc91c0556d577e249bb91d93d2908ecef5f246b988ede5f6fd62624b243a41a0d27eb440985362407ba566aee79c1838f823d408d7b7ebb11c1647f239f33711f2a34a42e8e023694092975f8d8fc718b233236cedf7859ae8f33422fa1cdab190c88868e3a22c0f98bf1c92b138dbbe2286d3d8d9101257ebca9224bb2d71bfbf75f2ccb6220f9dbb0dcee1b06eb5f21d29bd6bfbef93d057c92194b4991c9f6502162222155ef8d010548ab4d8db21165458500521279bfbe20d5eabb04a52a545cb082094ba8e4021de98b7ffb2052cbc355220475d84c920102662cff81da4a3ff01fccd28b7c0f674b717a81f88d87166a2f31a62e381f44405cdeddb5a904d841eff12a97382b739200461eb957c4ee3ce0ff91cc41e73182e4cb62a3b12d3d1e2c5c74b7962da9291e81de52d367788714aadea11d9d931fe86ae7db55eae1d5596ea6ac56cdb109d91d0d415b53ab3185d80931cc49b42db274290290d41c7bad7b09557bedce0131c3280e6a249694860c721be91e7010e4b715e40091b9f8f0850bef971819621b55dba5d740aaecd3dab1b0c0d437c135e83933811ac22cdf610934ab0a4141a784379d99db41fc42141a2e5a14523233947dfa619e479b0372809bbf4eee199aab4ddbfabd52b429e1950f7eb627c6ece063e419076883a256b129a395d18be060d10f1fef7268361874d978a9e5ec51b8ef9182bebb0d81425af5d7bd17e345985f9036b9ae0a3179af0094875fb6474f211752f3d3cad080642f12f170b59bd3bb2f6f4d673c16c42a7efba53a965a911167d6ec566853e04701f116372f2ec4fe873ff05b915f1744a3fb8b1066149d15ac4696d45db2967b8da1567ae824c9875251c8b61523b468372c00f40cee714e06090e3434a9ad9551149dbb305e1963c9a3e38145bcc65731989a6c2fd0141a9c38ae963deb1d09713da329b63364717dc6bb139a9766b2361f942977d135bd25a969c033d5f716131deb1cf37c6f026e94e12e0e938a56c868f03c9312a4d41c973f70e0441101269b31ada2b55e7835e6122f8d67c1723d2bdfa8d11f66a1901aa9fb702abb11be5024d3c30e90da757118746611bdbdaafa097d115153829411339b3718a111c7e1bfb4fb7234d42c10e8cc9d484cee7dddcd010b64552e0bcb3fec6c881084ee64d4dbf86936a3c1054cdd61f68d7b08b6bf1025e983ea1f62e8827020ff84724d6d1f835099bd0fcbec484d3371d1d54700fa0de55cd68e2da8fb220f77228c47780367e27380f4ebe0177a6d5ede7d0a0f27b5a147e075a03cb2a0f020e2d36326109bc0a30eddcc3bc074f514f63540ebaf437d5312b8a17f810e998a6049d50c9ad18d00e7992c756479d88d09de0e5b115215ec6edbb34ee0e3e09b80e26430c6a5c80e227f82ba679b1a756ee0e08760d1ddf494022cf70deff0835ace7b031e74c0dd8f1e24f94fb43756720dc37cf7397fbac24678e0daf945f5d64f9f85d4250d9d3a87b618ba11cb2f00d8c71aca8c364944a3c40d7d3bd9bf23e1b1045cf0d6f9ae967c59c9d9d8e90d639084bc323ba294e340d591e234d2616ecd9b0e0d50450af4cdbdb48ae780d49064faf121d0a172dd0d4362d377f81eac4cb600d3f5b463017d8c45ce0c0d3cf025872ea95f812f00d3c21bcecceda0ff3c730d3cf025872ea95f81ba00d3f5b463017d8c45df700d4362d377f81eac4e57e0d49064faf121d0a195bb0d50450af4cdbdb48da1e0d591e234d2616ecdcf840d639084bc323ba298b840d6f9ae967c59c9da1f1c0d7d3bd9bf23e1b1094f00d8c71aca8c364944fbdf0d9d3a87b618ba11d14120daf945f5d64f9f863e5d0dc37cf7397fbac24daeb0dd8f1e24f94fb437d3040deff0835ace7b0326d240e08760d1ddf49402bc270e227f82ba679b1a7ef890e3e09b80e26430c747e30e5b115215ec6edbbe09d0e7992c756479d88dbf380e998a6049d50c9add7ed0ebaf437d5312b8a248780eddcc3bc074f5150363f0f020e2d36326109c9d9c0f27b5a147e075a04b24e0f4ebe0177a6d5edf6e750f77228c47780367f23080fa0de55cd68e2daa01750fcbec484d3371d1e65670ff84724d6d1f8351b5781025e983ea1f62e894da31054cdd61f68d7b09e86a1084ee64d4dbf8694a71610b64552e0bcb3fedb4b710e8cc9d484cee7df307c111c7e1bfb4fb7236337d115153829411339b4dca9118746611bdbdaafb809511be5024d3c30e90f2a9511f66a1901aa9fb71ba4c122f8d67c1723d2bf96a01269b31ada2b55e79deac12a4d41c973f70e05f6ba12e0e938a56c868f1ff55131deb1cf37c6f028b95c135bd25a969c033d7d4a7139a9766b2361f94482c813da329b63364717fbff9141a9c38ae963deb3d802145bcc65731989a6e45a5149dbb305e1963c9c62b414e06090e3434a9afc8b41523b468372c00f4311721567ae824c98752541aab15ac4696d45db296a1a7e15f1744a3fb8b1068863616372f2ec4fe87401878f167d6ec566853e049944d16c42a7efba53a9684c3e170b59bd3bb2f6f501b881752f3d3cad080645b6ea179af0094875fb64a269c17e345985f9036b9dca31182bebb0d81425af8d3b41874d978a9e5ec51e9db018be060d10f1fef758a0619076883a256b129d6ea21950f7eb627c6ece3acfb199aab4ddbfabd52e9fe719e479b0372809bc2c0cc1a2e5a1452323394b667d1a784379d99db41ffde4b1ac22cdf610934ab456151b0c0d437c135e83cfbb81b55dba5d740aaed11c861b9f8f0850bef971c0f521be91e7010e4b71624d821c3280e6a2496948a31ea1c7bad7b09557bee11e031cc49b42db2742906e7b91d0d415b53ab31861f0eb1d5596ea6ac56cdb594261d9d931fe86ae7dba03731de52d367788714af9e661e2c5c74b7962da976d371e73182e4cb62a3b624a51eb957c4ee3ce0ffe30d51eff12a97382b739731951f44405cdeddb5a959ca81f88d87166a2f31ab9bcd1fccd28b7c0f674bca44c20102662cff81da4fec452052cbc355220476351742094ba8e4021de9916da720d5eabb04a52a54bda622116545850052127ff1782155ef8d010548abb2da92194b4991c9f65027dabe21d29bd6bfbef93d6f4f0220f9dbb0dcee1b0dadd3224bb2d71bfbf75f9b53c2286d3d8d91012585cc0d22c0f98bf1c92b14012cd22fa1cdab190c888dedc9233236cedf7859af07c1a23694092975f8d90424a5239f33711f2a34a4ac71023d408d7b7ebb11c96ead2407ba566aee79c207010243a41a0d27eb4411ea28246b988ede5f6fd6af60d249bb91d93d2908f5b2ef24ca9d6fc91c055764bdc24f83fcedc69700ade21e25249aab6607f66e13036254fa89de5d285655921f257964676bc364d806e7325a1c8f23b949252020dc25c8d1526b5af29fadac825ee78c67d0907362ed2e2612bab7f2c6732af522f263592bbde0a3cb5d3d882656fc9369665ba51ab932676f42c5cf3cab71c1b5269575a19d4ef96439daa26b27d3ba5152533833ad26ce0770f8d3cd257893b26e810e6955c1effcb9bf27009670586ced3cd05d02717951163a66cfc79cea272d09fc79bbad7da91e82740f29455d66e4792b4627534c6bfd22ae2e2524c276415470a7803aba672427734b19f417868eecaa22780ec0a4b75cba253cee278cf66ef7092c9d5cce8279768d0661551531853227a041e8be6daa8b676cb27a780a404294b35db74827ad24203b434993a638727b12bad83238f7b9657d27b396ce2c0cbee07251e27b46536c66c8e3000000
def P41 : ℕ := 0x27b396ce2c0cbee1826f327b12bad83238f7ca0b1a27ad24203b434994aaedf27a780a404294b36daa4727a041e8be6daa8c61351279768d0661551540cd15278cf66ef7092c9e4c1f52780ec0a4b75cba33e0e727734b19f417868fd1f40276415470a7803ac86e1727534c6bfd22ae2f00d3b2740f29455d66e4869bd0272d09fc79bbad7e7b9a22717951163a66cfd47d6127009670586ced3d9a08826e810e6955c1f009103526ce0770f8d3cd2639ce326b27d3ba5152534405f3269575a19d4ef964f2ff52676f42c5cf3cab7d15612656fc9369665ba5cc1f7263592bbde0a3cb6817f42612bab7f2c6732b9f1ec25ee78c67d090736d537d25c8d1526b5af2a0508e425a1c8f23b949252a17f9257964676bc364d8a2fbf254fa89de5d28565f1ec125249aab6607f66ea895024f83fcedc69700b708cb24ca9d6fc91c0557f4131249bb91d93d2908fe77fc246b988ede5f6fd738bdd243a41a0d27eb441a51be2407ba566aee79c28aa6d23d408d7b7ebb11d17ccb239f33711f2a34a52a9e323694092975f8d90bdd1e233236cedf7859af80b2322fa1cdab190c8895544822c0f98bf1c92b14751a42286d3d8d9101258ce416224bb2d71bfbf7600a751220f9dbb0dcee1b147ac621d29bd6bfbef93dd9d922194b4991c9f6502e5fd92155ef8d010548ac190032116545850052128631d520d5eabb04a52a551f9802094ba8e4021de9976c402052cbc3552204769304020102662cff81da55abf61fccd28b7c0f674c245931f88d87166a2f31b11f551f44405cdeddb5a9b031a1eff12a97382b739c7b941eb957c4ee3ce10035f041e73182e4cb62a3bb37a21e2c5c74b7962da9c659d1de52d367788714b47ccb1d9d931fe86ae7dbec86d1d5596ea6ac56cdba40461d0d415b53ab3186684c11cc49b42db274290b63d01c7bad7b09557bee582e51c3280e6a2496948e801c1be91e7010e4b716685881b9f8f0850bef972031ad1b55dba5d740aaed529b51b0c0d437c135e840f4361ac22cdf610934ab83a5a1a784379d99db4203aecf1a2e5a1452323394f23b419e479b0372809bc66b28199aab4ddbfabd53237d81950f7eb627c6ece732ef19076883a256b12a0e30518be060d10f1fef78ed441874d978a9e5ec521f02f182bebb0d81425afc15db17e345985f9036ba0fc65179af0094875fb64d493f1752f3d3cad080648ca5c170b59bd3bb2f6f53202916c42a7efba53a96b426b167d6ec566853e04c7c6216372f2ec4fe8740461e515f1744a3fb8b106b532715ac4696d45db296cda611567ae824c9875256cdd51523b468372c00f45b83814e06090e3434a9b26369149dbb305e1963c9ef1aa145bcc65731989a70c92b141a9c38ae963deb6506813da329b6336471822d8b139a9766b2361f946e5d4135bd25a969c033da2d78131deb1cf37c6f02b083d12e0e938a56c868f4448d12a4d41c973f70e0832911269b31ada2b55e7c1168122f8d67c1723d2c1c08811f66a1901aa9fb73dba511be5024d3c30e91143a2118746611bdbdaafd919b115153829411339b6e5e7111c7e1bfb4fb7238353410e8cc9d484cee7e12aee10b64552e0bcb3fefa8231084ee64d4dbf869693ba1054cdd61f68d7b0bce841025e983ea1f62e8b2d700ff84724d6d1f83538f340fcbec484d3371d20394e0fa0de55cd68e2dabcfc20f77228c477803680ebf50f4ebe0177a6d5ee1323c0f27b5a147e075a0671270f020e2d36326109e57c10eddcc3bc074f5151ebe60ebaf437d5312b8a3f9d90e998a6049d50c9af853e0e7992c756479d88f68b10e5b115215ec6edbd86730e3e09b80e26430c8ea4b0e227f82ba679b1a98eb90e08760d1ddf4940458530deff0835ace7b03406810dd8f1e24f94fb43969c50dc37cf7397fbac266f430daf945f5d64f9f87d0800d9d3a87b618ba11ea4330d8c71aca8c3649468a310d7d3bd9bf23e1b1221a50d6f9ae967c59c9dbaa670d639084bc323ba2b15970d591e234d2616ecf58910d50450af4cdbdb4a62570d49064faf121d0a31d510d4362d377f81eac66ca20d3f5b463017d8c4766540d3cf025872ea95f9a2740d3c21bcecceda100c3680d3cf025872ea95f99a350d3f5b463017d8c4755d20d4362d377f81eac653d80d49064faf121d0a2fc380d50450af4cdbdb4a38e70d591e234d2616ecf26c30d639084bc323ba2adb600d6f9ae967c59c9db67bd0d7d3bd9bf23e1b11d67c0d8c71aca8c364946367d0d9d3a87b618ba11e47e60daf945f5d64f9f876b8a0dc37cf7397fbac2601950dd8f1e24f94fb438f34d0deff0835ace7b033872e0e08760d1ddf49403d0130e227f82ba679b1a8fd780e3e09b80e26430c84ff30e5b115215ec6edbce2ed0e7992c756479d88ebbe60e998a6049d50c9aecf160ebaf437d5312b8a33a3b0eddcc3bc074f515122b70f020e2d36326109d84e60f27b5a147e075a0594830f4ebe0177a6d5ee04bb10f77228c47780367ffb640fa0de55cd68e2daad50b0fcbec484d3371d1f344f0ff84724d6d1f83527fcb1025e983ea1f62e8a13791054cdd61f68d7b0aa9d91084ee64d4dbf8695643510b64552e0bcb3fee6d9d10e8cc9d484cee7dfe53e111c7e1bfb4fb7236e430115153829411339b58963118746611bdbdaafc296a11be5024d3c30e90fcf9711f66a1901aa9fb725b8f122f8d67c1723d2c034371269b31ada2b55e7a78aa12a4d41c973f70e068d3212e0e938a56c868f29257131deb1cf37c6f02948f9135bd25a969c033d860f0139a9766b2361f9450bce13da329b63364718045cc141a9c38ae963deb45ab1145bcc65731989a6ec540149dbb305e1963c9cdf4a14e06090e3434a9b042531523b468372c00f4388291567ae824c98752548e8715ac4696d45db296a8b8e15f1744a3fb8b1068f48616372f2ec4fe87401f32c167d6ec566853e049fd4516c42a7efba53a968b29d170b59bd3bb2f6f507f5b1752f3d3cad080646183b179af0094875fb64a857717e345985f9036b9e26a1182bebb0d81425af92dc41874d978a9e5ec51ef56a18be060d10f1fef75df7519076883a256b129dc1ce1950f7eb627c6ece3fdf0199aab4ddbfabd52eeeae19e479b0372809bc30d6e1a2e5a1452323394bb1031a784379d99db420026be1ac22cdf610934ab49c7d1b0c0d437c135e83d401e1b55dba5d740aaed15ef11b9f8f0850bef971c4fcb1be91e7010e4b71628c111c3280e6a2496948a6e971c7bad7b09557bee158d71cc49b42db274290720bb1d0d415b53ab3186228241d5596ea6ac56cdb5c99c1d9d931fe86ae7dba37301de52d367788714afd0701e2c5c74b7962da979d971e73182e4cb62a3b653621eb957c4ee3ce0ffe5df71eff12a97382b73975d231f44405cdeddb5a95c6ab1f88d87166a2f31abc44b1fccd28b7c0f674bccb4c20102662cff81da5011cf2052cbc355220476375902094ba8e4021de991905c20d5eabb04a52a54bfbb82116545850052128011752155ef8d010548abb4c552194b4991c9f65027f82021d29bd6bfbef93d71110220f9dbb0dcee1b0dc8b7224bb2d71bfbf75f9ceec2286d3d8d91012585e48f22c0f98bf1c92b1402a2a22fa1cdab190c888e0407233236cedf7859af0914023694092975f8d90438ba239f33711f2a34a4ada1b23d408d7b7ebb11c980b52407ba566aee79c20811c243a41a0d27eb4411fa40246b988ede5f6fd6b0538249bb91d93d2908f5c13324ca9d6fc91c05576594224f83fcedc69700adeeac25249aab6607f66e13bf4254fa89de5d2856559d13257964676bc364d8078a425a1c8f23b94925202a5125c8d1526b5af29fae38825ee78c67d0907362f5402612bab7f2c6732af599a263592bbde0a3cb5d44532656fc9369665ba51b1c52676f42c5cf3cab71c755269575a19d4ef9643a2c026b27d3ba51525338383e26ce0770f8d3cd2578d5026e810e6955c1effcbd5e27009670586ced3cd09002717951163a66cfc79fb2272d09fc79bbad7da94502740f29455d66e4792d5427534c6bfd22ae2e25407276415470a7803aba689327734b19f417868eecbcd2780ec0a4b75cba253ddb278cf66ef7092c9d5cd9e279768d066155153185b927a041e8be6daa8b6772927a780a404294b35db78527ad24203b434993a63aa27b12bad83238f7b9658d27b396ce2c0cbee07252127b46536c66c8e3000000
def P42 : ℕ := 0x1a2e5a1452323393a7b1f19e479b0372809bb232c5199aab4ddbfabd51e6d4b1950f7eb627c6ecd3d3e919076883a256b128ded4318be060d10f1fef665e8f1874d978a9e5ec50fc65d182bebb0d81425aea4ecc17e345985f9036b8f9606179af0094875fb63c41871752f3d3cad0806381f4e170b59bd3bb2f6f42cfd216c42a7efba53a95b4ae1167d6ec566853e03cdbc816372f2ec4fe873f5166815f1744a3fb8b105c5afb15ac4696d45db295e33c61567ae824c987524877131523b468372c00f37afa114e06090e3434a9a4a757149dbb305e1963c918080145bcc65731989a63a156141a9c38ae963dea9705b13da329b63364717593c4139a9766b2361f93a90d7135bd25a969c033ce1bd1131deb1cf37c6f01f388012e0e938a56c868e8b55712a4d41c973f70dfce2861269b31ada2b55e70ff32122f8d67c1723d2b6ead811f66a1901aa9fb69413311be5024d3c30e906e32d118746611bdbdaaf369e9115153829411339acf5c5111c7e1bfb4fb722e7b7610e8cc9d484cee7d7a66b10b64552e0bcb3fe657bb1084ee64d4dbf868d76521054cdd61f68d7b02e3071025e983ea1f62e8272ce0ff84724d6d1f834b04630fcbec484d3371d17dd4a0fa0de55cd68e2da3a18c0f77228c477803678ea940f4ebe0177a6d5ed95cbb0f27b5a147e0759fec6970f020e2d363261096d7360eddcc3bc074f514a947c0ebaf437d5312b89ccaae0e998a6049d50c9a87d770e7992c756479d88887740e5b115215ec6edb6caed0e3e09b80e26430c253ad0e227f82ba679b1a31c370e08760d1ddf493fe09270deff0835ace7b02dd9e70dd8f1e24f94fb4335f000dc37cf7397fbac2085980daf945f5d64f9f8207380d9d3a87b618ba118fa9a0d8c71aca8c364940ff960d7d3bd9bf23e1b0cb55d0d6f9ae967c59c9d65bc90d639084bc323ba25e3fd0d591e234d2616eca43590d50450af4cdbdb4568e20d49064faf121d09e3f050d4362d377f81eac1a8e60d3f5b463017d8c42bc920d3cf025872ea95f5121a0d3c21bcecceda0fc4be80d3cf025872ea95f53b090d3f5b463017d8c430e770d4362d377f81eac223ce0d49064faf121d09ee3020d50450af4cdbdb46360a0d591e234d2616ecb39c70d639084bc323ba2703d10d6f9ae967c59c9d7a5280d7d3bd9bf23e1b0e28700d8c71aca8c3649429c8b0d9d3a87b618ba11ac1a30daf945f5d64f9f83f88d0dc37cf7397fbac22a1760dd8f1e24f94fb435a5a90deff0835ace7b0304ba00e08760d1ddf49400a63b0e227f82ba679b1a5e4f70e3e09b80e26430c5486d0e5b115215ec6edb9ec080e7992c756479d88bd5480e998a6049d50c9abf8690ebaf437d5312b8a073280eddcc3bc074f514e6aec0f020e2d36326109adc110f27b5a147e075a02fa550f4ebe0177a6d5eddbfda0f77228c47780367d7d990fa0de55cd68e2da865010fcbec484d3371d1cd1bd0ff84724d6d1f83502a6a1025e983ea1f62e87cb011054cdd61f68d7b086e071084ee64d4dbf869334c510b64552e0bcb3fec4a4d10e8cc9d484cee7ddcdce111c7e1bfb4fb7234d861115153829411339b388f8118746611bdbdaafa342611be5024d3c30e90de54011f66a1901aa9fb707beb122f8d67c1723d2be5f0d1269b31ada2b55e78adc212a4d41c973f70e04cc5612e0e938a56c868f0db54131deb1cf37c6f0279b9b135bd25a969c033d6bd04139a9766b2361f943712213da329b63364717eb42f141a9c38ae963deb2d1f5145bcc65731989a6d4535149dbb305e1963c9b67c314e06090e3434a9aed3241523b468372c00f4221261567ae824c98752532f8615ac4696d45db2969346515f1744a3fb8b1067a50c16372f2ec4fe87400ab3a167d6ec566853e048bcb316c42a7efba53a9677946170b59bd3bb2f6f4f4d191752f3d3cad080644eceb179af0094875fb64960f517e345985f9036b9d08ca182bebb0d81425af816751874d978a9e5ec51de48318be060d10f1fef74d4d519076883a256b129cbd561950f7eb627c6ece2ff80199aab4ddbfabd52df62819e479b0372809bc21ab51a2e5a1452323394ac3fa1a784379d99db41ff3f491ac22cdf610934ab3ba801b0c0d437c135e83c637e1b55dba5d740aaed087941b9f8f0850bef971b7d951be91e7010e4b7161bee81c3280e6a24969489a6621c7bad7b09557bee0957d1cc49b42db274290662231d0d415b53ab318616e361d5596ea6ac56cdb514421d9d931fe86ae7db986511de52d367788714af23f71e2c5c74b7962da96f56c1e73182e4cb62a3b5af6f1eb957c4ee3ce0ffdbe261eff12a97382b7396c15f1f44405cdeddb5a952ede1f88d87166a2f31ab30601fccd28b7c0f674bc3b3020102662cff81da4f856d2052cbc3552204762ecd42094ba8e4021de9910b3220d5eabb04a52a54b7a0c2116545850052127f93352155ef8d010548abad16e2194b4991c9f65027808021d29bd6bfbef93d69ca4220f9dbb0dcee1b0d576e224bb2d71bfbf75f960b42286d3d8d91012585795722c0f98bf1c92b13fc1e022fa1cdab190c888d9e99233236cedf7859af02e9e23694092975f8d903d8d5239f33711f2a34a4a7ce223d408d7b7ebb11c926172407ba566aee79c202909243a41a0d27eb4411a4a8246b988ede5f6fd6ab20c249bb91d93d2908f5706424ca9d6fc91c055760abf24f83fcedc69700ada26625249aab6607f66e0f1dc254fa89de5d285655551b257964676bc364d8032be25a1c8f23b949251fe66f25c8d1526b5af29faa19b25ee78c67d0907362b53b2612bab7f2c6732af1b6f263592bbde0a3cb5d07f42656fc9369665ba5177242676f42c5cf3cab718e65269575a19d4ef96436b7326b27d3ba51525338028826ce0770f8d3cd257592426e810e6955c1effc8aaf27009670586ced3ccd7c12717951163a66cfc76fd6272d09fc79bbad7da65cb2740f29455d66e479001927534c6bfd22ae2e2280a276415470a7803aba3dc827734b19f417868eea2282780ec0a4b75cba251551278cf66ef7092c9d5a623279768d06615515315f4127a041e8be6daa8b651a827a780a404294b35d92f027ad24203b434993a3ff527b12bad83238f7b942ae27b396ce2c0cbee07030d27b46536c66c8e2ffdeaa27b396ce2c0cbee07048227b12bad83238f7b9459c27ad24203b434993a445f27a780a404294b35d98da27a041e8be6daa8b65917279768d06615515316839278cf66ef7092c9d5b0aa2780ec0a4b75cba25216c27734b19f417868eeafdc276415470a7803aba4d1927534c6bfd22ae2e238fd2740f29455d66e47912b4272d09fc79bbad7da7a142717951163a66cfc785d427009670586ced3ccef7a26e810e6955c1effca42926ce0770f8d3cd257746626b27d3ba515253381f99269575a19d4ef96438a5a2676f42c5cf3cab71af292656fc9369665ba5199cd263592bbde0a3cb5d2c8a2612bab7f2c6732af41fa25ee78c67d0907362ddc325c8d1526b5af29facc2825a1c8f23b94925201308257964676bc364d80616d254fa89de5d28565585e925249aab6607f66e124d324f83fcedc69700add78f24ca9d6fc91c055764222249bb91d93d2908f5aa0c246b988ede5f6fd6aee04243a41a0d27eb4411e2fa2407ba566aee79c2069c023d408d7b7ebb11c9693e239f33711f2a34a4ac28323694092975f8d90420fd233236cedf7859af0795922fa1cdab190c888debf122c0f98bf1c92b14011e12286d3d8d91012585cc0f224bb2d71bfbf75f9b630220f9dbb0dcee1b0dafba21d29bd6bfbef93d6f7ce2194b4991c9f65027de952155ef8d010548abb327c2116545850052127ff74a20d5eabb04a52a54be1372094ba8e4021de99175812052cbc35522047635a5620102662cff81da4ff6311fccd28b7c0f674bcaf471f88d87166a2f31aba7da1f44405cdeddb5a95a9ca1eff12a97382b73973fcf1eb957c4ee3ce0ffe402b1e73182e4cb62a3b635191e2c5c74b7962da977ecd1de52d367788714afb1211d9d931fe86ae7dba17581d5596ea6ac56cdb5a9381d0d415b53ab31862072f1cc49b42db2742906ff321c7bad7b09557bee136b61c3280e6a2496948a4bda1be91e7010e4b716268b31b9f8f0850bef971c2bc81b55dba5d740aaed13a461b0c0d437c135e83d1ac61ac22cdf610934ab476741a784379d99db42000000
def P43 : ℕ := 0x1a2e5a1452323395c832919e479b0372809bd38241199aab4ddbfabd53f081d1950f7eb627c6ecf3bddf19076883a256b12ad2a1718be060d10f1fef84f1e61874d978a9e5ec52db3ca182bebb0d81425b0799cf17e345985f9036bac420a179af0094875fb65851e61752f3d3cad0806539750170b59bd3bb2f6f5db2ac16c42a7efba53a9759bb9167d6ec566853e0569db116372f2ec4fe8740e4c6615f1744a3fb8b1075080215ac4696d45db29765ab81567ae824c98752601ac51523b468372c00f4ed2d714e06090e3434a9bb4cc7149dbb305e1963ca7aad1145bcc65731989a795322141a9c38ae963debeac2d13da329b63364718a5c1a139a9766b2361f94ee820135bd25a969c033e20471131deb1cf37c6f032b4cd12e0e938a56c868fbc79b12a4d41c973f70e0f8cfe1269b31ada2b55e834410122f8d67c1723d2c8cc4211f66a1901aa9fb7ac14311be5024d3c30e91803f4118746611bdbdab042d6a115153829411339bd5dfa111c7e1bfb4fb723e8a4d10e8cc9d484cee7e75dc910b64552e0bcb3ff5b97a1084ee64d4dbf869c84431054cdd61f68d7b119ef11025e983ea1f62e90de6f0ff84724d6d1f8359216f0fcbec484d3371d25ad6c0fa0de55cd68e2db126660f77228c47780368625bf0f4ebe0177a6d5ee64fc80f27b5a147e075a0b730f0f020e2d3632610a33e9a0eddcc3bc074f5156b8430ebaf437d5312b8a8ac490e998a6049d50c9b41e4f0e7992c756479d893e8eb0e5b115215ec6edc1ee5e0e3e09b80e26430cd3a6a0e227f82ba679b1adc78c0e08760d1ddf494087a5a0deff0835ace7b03812370dd8f1e24f94fb43d5fa40dc37cf7397fbac2a4fc20daf945f5d64f9f8b9c130d9d3a87b618ba1225b4a0d8c71aca8c36494a2d3a0d7d3bd9bf23e1b15b10e0d6f9ae967c59c9df269a0d639084bc323ba2e7efc0d591e234d2616ed2af8f0d50450af4cdbdb4da7510d49064faf121d0a650aa0d4362d377f81eac98eb90d3f5b463017d8c4a77860d3cf025872ea95fca31d0d3c21bcecceda103b3e20d3cf025872ea95fc7ad80d3f5b463017d8c4a26f30d4362d377f81eac915cb0d49064faf121d0a5af500d50450af4cdbdb4cdd750d591e234d2616ed1bd150d639084bc323ba2d63c40d6f9ae967c59c9dde27f0d7d3bd9bf23e1b1443e60d8c71aca8c36494896d60d9d3a87b618ba1209b750daf945f5d64f9f89b2960dc37cf7397fbac283c5f0dd8f1e24f94fb43b22190deff0835ace7b035aa3c0e08760d1ddf49405e7a30e227f82ba679b1ab09c90e3e09b80e26430ca51430e5b115215ec6edbed9770e7992c756479d890a7e40e998a6049d50c9b0b0c20ebaf437d5312b8a511cb0eddcc3bc074f5152f0630f020e2d36326109f48e30f27b5a147e075a074f060f4ebe0177a6d5ee1fcec0f77228c477803681a38a0fa0de55cd68e2dac744e0fcbec484d3371d20cadf0ff84724d6d1f83540dd71025e983ea1f62e8b992e1054cdd61f68d7b0c27651084ee64d4dbf8696d9c410b64552e0bcb3fefdb5910e8cc9d484cee7e14b53111c7e1bfb4fb723842c7115153829411339b6e0a4118746611bdbdaafd797d11be5024d3c30e91118a311f66a1901aa9fb739dba122f8d67c1723d2c16fa61269b31ada2b55e7bad8012a4d41c973f70e07bb9312e0e938a56c868f3ba67131deb1cf37c6f02a6ada135bd25a969c033d97cc3139a9766b2361f94621b313da329b63364718155e2141a9c38ae963deb56519145bcc65731989a6fca18149dbb305e1963c9ddeb014e06090e3434a9b13c641523b468372c00f447d021567ae824c98752557e4415ac4696d45db296b764a15f1744a3fb8b1069da5d16372f2ec4fe87402d438167d6ec566853e04ad99f16c42a7efba53a9698a5f170b59bd3bb2f6f51529c1752f3d3cad080646e714179af0094875fb64b4fff17e345985f9036b9eecf0182bebb0d81425af9eff01874d978a9e5ec51fb38a18be060d10f1fef76999d19076883a256b129e78141950f7eb627c6ece4b068199aab4ddbfabd52f9d6d19e479b0372809bc3b8881a2e5a1452323394c588b1a784379d99db4200cac71ac22cdf610934ab53d191b0c0d437c135e83ddd601b55dba5d740aaed1f8eb1b9f8f0850bef971ce68e1be91e7010e4b71631fad1c3280e6a2496948aff1d1c7bad7b09557bee1e6581cc49b42db2742907ab461d0d415b53ab31862afc91d5596ea6ac56cdb64e6c1d9d931fe86ae7dbab9381de52d367788714b04fbf1e2c5c74b7962da981a3b1e73182e4cb62a3b6cd691eb957c4ee3ce0ffed56f1eff12a97382b7397d21a1f44405cdeddb5a96392d1f88d87166a2f31ac34651fccd28b7c0f674bd390b20102662cff81da507d3e2052cbc3552204763debc2094ba8e4021de991f75020d5eabb04a52a54c607f21165458500521280741b2155ef8d010548abbace52194b4991c9f6502856a521d29bd6bfbef93d76d94220f9dbb0dcee1b0e2345224bb2d71bfbf75fa278e2286d3d8d910125863b4f22c0f98bf1c92b1407f1122fa1cdab190c888e571f233236cedf7859af0e29223694092975f8d904884f239f33711f2a34a4b27fc23d408d7b7ebb11c9cceb2407ba566aee79c20cbaf243a41a0d27eb44124338246b988ede5f6fd6b4c9d249bb91d93d2908f6070d24ca9d6fc91c055769d9824f83fcedc69700ae318625249aab6607f66e17d59254fa89de5d285655dd0b257964676bc364d80b73625a1c8f23b9492520678425c8d1526b5af29fb1f6425ee78c67d09073632fcb2612bab7f2c6732af92da263592bbde0a3cb5d7c4e2656fc9369665ba51e8812676f42c5cf3cab71fcd9269575a19d4ef9643d71126b27d3ba515253386b6326ce0770f8d3cd257bf4e26e810e6955c1effcee3b27009670586ced3cd38c12717951163a66cfc7ce5c272d09fc79bbad7dac1e82740f29455d66e47959e027534c6bfd22ae2e27f8c276415470a7803aba931727734b19f417868eef5542780ec0a4b75cba25666a278cf66ef7092c9d5f53a279768d0661551531ac6527a041e8be6daa8b69cea27a780a404294b35ddc6027ad24203b434993a87a227b12bad83238f7b988a827b396ce2c0cbee07476227b46536c66c8e300216a27b396ce2c0cbee0745b527b12bad83238f7b9854927ad24203b434993a828e27a780a404294b35dd59227a041e8be6daa8b69460279768d0661551531a219278cf66ef7092c9d5e9282780ec0a4b75cba25588d27734b19f417868eee5a7276415470a7803aba819627534c6bfd22ae2e26c322740f29455d66e47944a7272d09fc79bbad7daaaca2717951163a66cfc7b55327009670586ced3cd1dc726e810e6955c1effcd14a26ce0770f8d3cd257a06026b27d3ba515253384a71269575a19d4ef9643b4152676f42c5cf3cab71d7cc2656fc9369665ba51c15d263592bbde0a3cb5d530a2612bab7f2c6732af677025ee78c67d0907363023425c8d1526b5af29faef9925a1c8f23b9492520357d257964676bc364d8082ea254fa89de5d285655a67125249aab6607f66e1446924f83fcedc69700adf63724ca9d6fc91c055765fe1249bb91d93d2908f5c6e6246b988ede5f6fd6b09fb243a41a0d27eb4411fe112407ba566aee79c2083fb23d408d7b7ebb11c9829f239f33711f2a34a4adb0e23694092975f8d90438b4233236cedf7859af0903f22fa1cdab190c888e020922c0f98bf1c92b140272f2286d3d8d91012585e094224bb2d71bfbf75f9c9ef220f9dbb0dcee1b0dc2b621d29bd6bfbef93d70a082194b4991c9f65027f0102155ef8d010548abb433a21165458500521280074c20d5eabb04a52a54bf07f2094ba8e4021de99184112052cbc3552204763683020102662cff81da5003581fccd28b7c0f674bcbbbb1f88d87166a2f31abb39d1f44405cdeddb5a95b4de1eff12a97382b73974a341eb957c4ee3ce0ffe49e31e73182e4cb62a3b63e261e2c5c74b7962da9787301de52d367788714afb8db1d9d931fe86ae7dba1e691d5596ea6ac56cdb5afa21d0d415b53ab318620cf21cc49b42db2742907044f1c7bad7b09557bee13b2d1c3280e6a2496948a4fac1be91e7010e4b71626be11b9f8f0850bef971c2e531b55dba5d740aaed13c2d1b0c0d437c135e83d1c0a1ac22cdf610934ab477151a784379d99db42000000

def P50 : ℕ := 0x27b254d7338306374b6f227ac245d4704f4790c3a127a1d5b732478b6a15a1927936c1bf19397aead5e62780ec0a4b75cb7c60a8a276a5b4769d277efefa3f274fc0dd0d2ca68e45a4f273125175ab0458c81f65270e918245aeace1974c726e810e6955c1edfbd4c326bdaf4687bc035cb50e0268f79da12c86e91aeea3265d7f0ac50003398d6a12627ce6f46a3608b8786525ee78c67d09071b1ba0925b18ff2518bea1f3322c257126f21db5b40684ef5252d51dcbe621491b72f724e625da4fb433180d579249bb91d93d290787db0e244e22dd0678390bc897623fd7b4b9f84176a3438723a9db9146c87ce9bc6a223535dc2fb75847e78ad022fa1cdab190c8759059f229e34aee803f3eccc205223fc1e9f9e1febc1b5fa21dee2012d9856d0da5d7217bb32b84d5d60b4509b2116545850052117b2c8620aee525884ae456d6568204585d5f30a51d182a561fda5747120340d5ce97c1f6d7ae6e32d57e83b67c1eff12a97382b72bb224e1e8f40fe47faa794e1e4c1e1e28c5a001ddc67e3e51dabed4594c9e242cd6881d38b21f18d427f4d92b81cc49b42db274284d495b1c4fcce611a58460c68031bda6b772e040e1a9f3291b649b9280e8034c371221aee81f6ceb52a84081e41a784379d99db4163673c1a0204fce4863da861eff198beb61325364e02a6e819161b7c85375a11b408c18a0ba0da195e3cb78b93182bebb0d81425a750de717b7d4d49a6740372cb7a174499ae1e7185e91313d16d25e2e13398a6536f5b166145f56b40c096a218115f1744a3fb8b0ff9aa2b15830c0cd00e1042d41b815162faca1382754fd85a14ab011dc0311658ffdc21441a1ce2af083d35c42f13da329b633647122984c1374d3c82e65921e3a7911311a4f285a3115841c1212b0c509b959696c96a3312525244cb37743b74efb11f66a1901aa9fb238caa119d2930b7c5e3a8d16fd1146ab626c72eb3d0769310f30ba813b750bc01e7e10a26416acc32f19d842a1054cdd61f68d7ac86236100a61196387350c518950fc33516f4d95391fa9fe0f7f60019585b41c777d70f3ef70161af7e030b6100f020e2d363261065c3c30ec8b8846c98079520b730e9307e8ee3b64e641ff00e610d19a072f98d3e35c0e32d7ad2b7f64c14c11f0e08760d1ddf493d4dd7e0de1f5716d8cbb3a739800dbf61dc588b228e7e1fe0da0c616a60ec18ba4c680d862bac4968f028d9ef30d6f9ae967c59c9b3c9070d5d1ad7c1a7d067b7a740d4eb13c80f3dcab0afc40d4462966c36739ac36910d3e321c7fb861db264440d3c21bcecceda0df31630d3e321c7fb861db4a3300d4462966c36739b0b6a10d4eb13c80f3dcab773d70d5d1ad7c1a7d0684860f0d6f9ae967c59c9bf20570d862bac4968f029b46cd0da0c616a60ec18ca4a490dbf61dc588b228fa3c0f0de1f5716d8cbb3bbf6940e08760d1ddf493ec05160e32d7ad2b7f64c2e5b6b0e610d19a072f98eff93d0e9307e8ee3b64e82bafa0ec8b8846c980797335f00f020e2d36326108988b40f3ef70161af7e05721310f7f60019585b41f095a20fc33516f4d95394b87af100a61196387350f3c42c1054cdd61f68d7af9ea7b10a26416acc32f1d1f8b110f30ba813b750bf78fad1146ab626c72eb40af5a3119d2930b7c5e3acab60211f66a1901aa9fb645e9512525244cb37743fb67a312b0c509b95969710de561311a4f285a3115cf015f1374d3c82e659223214ab13da329b633647174a4d11441a1ce2af083d8b88c014ab011dc031165e9940915162faca138275ad5b1115830c0cd00e1048eccb115f1744a3fb8b105f5a58166145f56b40c09d414fd16d25e2e13398a6c1c570174499ae1e7185f040a7017b7d4d49a67403ea4993182bebb0d81425af153fb18a0ba0da195e3d38be0e19161b7c85375a1a1853b198beb61325364e8e25041a0204fce4863db16ff3b1a784379d99db41f9d3ce1aee81f6ceb52a8dca6921b649b9280e8035657b4e1bda6b772e040e25211e11c4fcce611a5846bacc0c1cc49b42db2742902253d1d38b21f18d4280091ad31dabed4594c9e24ef411f1e1e28c5a001ddd31692f1e8f40fe47faa7a1ef8841eff12a97382b73938dc51f6d7ae6e32d57f63f1aa1fda5747120340e453512204585d5f30a51e08c95020aee525884ae46669d232116545850052127d44d4217bb32b84d5d61bf93d621dee2012d9856e2260f9223fc1e9f9e1fece038b3229e34aee803f3ff55ed222fa1cdab190c888c11e423535dc2fb75849255eef23a9db9146c87cfe4be1523fd7b4b9f84177f7bcfb244e22dd06783921ce6e8249bb91d93d2908f481e824e625da4fb4332fa2eae252d51dcbe6214aa1eb24257126f21db5b41fc568025b18ff2518bea3953d6525ee78c67d0907362414a2627ce6f46a360a77f83a265d7f0ac50003567cfea268f79da12c86eaf9e6bb26bdaf4687bc037bad1c226e810e6955c1effc6d35270e918245aead02bb881273125175ab045aeca740274fc0dd0d2ca6b1bc470276a5b4769d278149ea462780ec0a4b75cba2529c127936c1bf19397d5ed37427a1d5b732478b92aeb3527ac245d4704f4a30a3c727b254d733830662ba81b27b46536c66c8e3000000
def P51 : ℕ := 0x27b254d73383068e29ab427ac245d4704f4cd089f827a1d5b732478bbb48a1827936c1bf19397fd2e9a62780ec0a4b75cbc846f98276a5b4769d2783951208274fc0dd0d2ca6d537a85273125175ab045d119266270e918245aead23e79f826e810e6955c1f1fda0f126bdaf4687bc039ab0e98268f79da12c86ecd9be8a265d7f0ac50003737cfc72627ce6f46a360c38a89525ee78c67d0907514261c25b18ff2518bea538d64f257126f21db5b43921ef5252d51dcbe6214c2a5a8a24e625da4fb433475b881249bb91d93d290a6395d9244e22dd06783937ff10223fd7b4b9f841794f25bd23a9db9146c87d130ea9423535dc2fb7584a66b0f022fa1cdab190c89c2e7f9229e34aee803f41221477223fc1e9f9e1fee03266521dee2012d9856f3bdc52217bb32b84d5d62cfefa721165458500521384d13920aee525884ae4765a79d204585d5f30a51eff9cd91fda5747120340f341a341f6d7ae6e32d5804b2e941eff12a97382b7473665e1e8f40fe47faa7af7ae801e1e28c5a001dde033c211dabed4594c9e25ba6e8b1d38b21f18d4280cdde421cc49b42db27429c0b84c1c4fcce611a584773667d1bda6b772e040e304e9ad1b649b9280e803612c4b01aee81f6ceb52a984941a1a784379d99db429c96701a0204fce4863dbb4c65b198beb61325364f271ea019161b7c85375a235ddfa18a0ba0da195e3dc8a14d182bebb0d81425b7cebd917b7d4d49a6740471befb174499ae1e7185f87852716d25e2e13398a7416c20166145f56b40c0a500d4015f1744a3fb8b10d7c8c515830c0cd00e10503d4e215162faca1382761f1fb014ab011dc0311665836db1441a1ce2af083df72aab13da329b6336471dd65e81374d3c82e659229814371311a4f285a3116325de712b0c509b95969771b5a912525244cb3774459d6de11f66a1901aa9fbc0822d119d2930b7c5e3b24a9cc1146ab626c72eb462d4dc10f30ba813b750c4d750010a26416acc32f225fe3f1054cdd61f68d7b4c29e3100a611963873514456920fc33516f4d95399a85c20f7f60019585b423e17a30f3ef70161af7e0a33efb0f020e2d3632610d459c20ec8b8846c98079bcd1620e9307e8ee3b64ecb379d0e610d19a072f99376d910e32d7ad2b7f64c74dda80e08760d1ddf49431ab330de1f5716d8cbb400d64c0dbf61dc588b2293e6aea0da0c616a60ec190ddd9e0d862bac4968f02de53c80d6f9ae967c59ca01bc030d5d1ad7c1a7d06c6c5560d4eb13c80f3dcaf96b8b0d4462966c36739f27b7f0d3e321c7fb861df649e90d3c21bcecceda120ce9f0d3e321c7fb861df40b190d4462966c36739edfba70d4eb13c80f3dcaf2a7cc0d5d1ad7c1a7d06bdba2c0d6f9ae967c59c9f665400d862bac4968f02d0ac970da0c616a60ec18fde0800dbf61dc588b2292c11b70de1f5716d8cbb3ec1a300e08760d1ddf4941a84ac0e32d7ad2b7f64c5b44860e610d19a072f991b58f30e9307e8ee3b64eac9dee0ec8b8846c980799ba8590f020e2d3632610b0965d0f3ef70161af7e07cd57d0f7f60019585b4214fb920fc33516f4d95396ea9e2100a6119638735115ace31054cdd61f68d7b1aa39c10a26416acc32f1f18bca10f30ba813b750c1605f71146ab626c72eb4285807119d2930b7c5e3ae70d1611f66a1901aa9fb7fb2a212525244cb3774415c0a812b0c509b9596972a44091311a4f285a3115e77b2d1374d3c82e6592249a9c013da329b63364718b5c151441a1ce2af083da168da14ab011dc031165fea36115162faca138275c19fd315830c0cd00e104a24cce15f1744a3fb8b10721b86166145f56b40c09e61cbd16d25e2e13398a6d3190c174499ae1e7185f14aefc17b7d4d49a67403fa43ef182bebb0d81425b00a8d818a0ba0da195e3d4771ea19161b7c85375a1af9c66198beb61325364e9ba3a01a0204fce4863db23e93c1a784379d99db42062cfb1aee81f6ceb52a8e872891b649b9280e803570bd9e1bda6b772e040e25cce0d1c4fcce611a5846c5058b1cc49b42db274290bdf7c1d38b21f18d42801259331dabed4594c9e24f806fa1e1e28c5a001ddd39b9d61e8f40fe47faa7a26d73e1eff12a97382b739afdd31f6d7ae6e32d57f6af6481fda5747120340e4bd177204585d5f30a51e0f00ac20aee525884ae466c72a221165458500521282bb9f217bb32b84d5d61c4af1121dee2012d9856e2723c6223fc1e9f9e1fece4a630229e34aee803f3ff97a1c22fa1cdab190c888fde1523535dc2fb7584928df2123a9db9146c87cfe7f56023fd7b4b9f84177faae75244e22dd06783921f95a7249bb91d93d2908f6f10224e625da4fb4332fc6139252d51dcbe6214aa3e435257126f21db5b41fe192b25b18ff2518bea396ccc125ee78c67d0907363a06e2627ce6f46a360a792a3a265d7f0ac50003568d7de268f79da12c86eafac7ba26bdaf4687bc037bb8ee526e810e6955c1effd0995270e918245aead02c373a273125175ab045aed0b6c274fc0dd0d2ca6b1c112b276a5b4769d27814a22ad2780ec0a4b75cba2550f127936c1bf19397d5eec8c27a1d5b732478b92af95427ac245d4704f4a30aa0f27b254d733830662ba9ac27b46536c66c8e3000000
def P52 : ℕ := 0x1a0204fce4863d8662c6d198beb61325364bf4bcff19161b7c853759f1ec63f18a0ba0da195e3acbece6182bebb0d81425899bbc717b7d4d49a67401a73b91174499ae1e7185cd4ddcd16d25e2e13398a4a5d713166145f56b40c07cac75b15f1744a3fb8b0e68154515830c0cd00e102a8fd3415162faca138273d8733814ab011dc031164250ac21441a1ce2af083bd6d9af13da329b633646fcf502c1374d3c82e659209b9f131311a4f285a311446f3be12b0c509b95969596c5bd12525244cb377428ed52411f66a1901aa9fa04e729119d2930b7c5e3977f2681146ab626c72eb2c4824110f30ba813b750abd0c7410a26416acc32f0a309021054cdd61f68d79d6350b100a6119638734fdaf2eb0fc33516f4d95383d47b00f7f60019585b40ec97030f3ef70161af7df5d17040f020e2d363260f9928e80ec8b8846c980788c393d0e9307e8ee3b64da4dccc0e610d19a072f981af7a10e32d7ad2b7f64b61f6fb0e08760d1ddf4932800e90de1f5716d8cbb300182b0dbf61dc588b228464b450da0c616a60ec181e11450d862bac4968f01f691ee0d6f9ae967c59c921be2a0d5d1ad7c1a7d05ee473e0d4eb13c80f3dca282b1e0d4462966c367392838bf0d3e321c7fb861d32c6dd0d3c21bcecceda063cf420d3e321c7fb861d3d586e0d4462966c367393d60860d4eb13c80f3dca47f0d10d5d1ad7c1a7d0618b5ab0d6f9ae967c59c956e3340d862bac4968f02367e940da0c616a60ec1868d9a60dbf61dc588b2289c06a70de1f5716d8cbb360e0fc0e08760d1ddf49393f4cd0e32d7ad2b7f64bd936d00e610d19a072f989da7880e9307e8ee3b64e3324350ec8b8846c980792642f20f020e2d36326103f23180f3ef70161af7e00f33500f7f60019585b41ab0a8d0fc33516f4d9539084b29100a61196387350b2c2a41054cdd61f68d7abb110510a26416acc32f195350210f30ba813b750bbcd0161146ab626c72eb3d2290b119d2930b7c5e3a93cbe111f66a1901aa9fb2f46f012525244cb37743c8130612b0c509b959696df3dd31311a4f285a31159f06831374d3c82e6592203b18013da329b633647147cbd81441a1ce2af083d602ceb14ab011dc031165bfa8b915162faca13827584d41315830c0cd00e104679e3a15f1744a3fb8b10397900166145f56b40c09af75bf16d25e2e13398a69e5da4174499ae1e7185ee1cfc817b7d4d49a67403c93218182bebb0d81425ad1560d18a0ba0da195e3d19d05d19161b7c85375a1839ec8198beb61325364e713d1b1a0204fce4863dafb0d731a784379d99db41ded0051aee81f6ceb52a8c288eb1b649b9280e80354c3c301bda6b772e040e239a9f31c4fcce611a5846a334341cc49b42db27428eb569f1d38b21f18d427ff30ecb1dabed4594c9e24d9f1431e1e28c5a001ddd1ccf4c1e8f40fe47faa7a0b0e9b1eff12a97382b73804e0a1f6d7ae6e32d57f5156851fda5747120340e333919204585d5f30a51df7674820aee525884ae4655cffd2116545850052126d07ad217bb32b84d5d61afe1f521dee2012d9856e1335ce223fc1e9f9e1fecd18fd5229e34aee803f3fe733fd22fa1cdab190c887e60f823535dc2fb758491823f123a9db9146c87cfd7f52c23fd7b4b9f84177eb6271244e22dd067839210f725249bb91d93d2908e8f97324e625da4fb4332ef0a2e252d51dcbe6214a97275c257126f21db5b41f1f04e25b18ff2518bea38b31c425ee78c67d09073588d502627ce6f46a360a6e9914265d7f0ac5000355ec2e0268f79da12c86eaf1292c26bdaf4687bc037b2612526e810e6955c1eff44716270e918245aead023da84273125175ab045ae50f1c274fc0dd0d2ca6b146ff1276a5b4769d278142d74c2780ec0a4b75cba1e563f27936c1bf19397d583d6f27a1d5b732478b92490c527ac245d4704f4a2a831527b254d7338306625bf6127b46536c66c8e2fa4d8927b254d73383066262bd327ac245d4704f4a2b5daa27a1d5b732478b925db4b27936c1bf19397d59f9d52780ec0a4b75cba208690276a5b4769d2781457db4274fc0dd0d2ca6b178ebb273125175ab045ae8a8b1270e918245aead027f16e26e810e6955c1eff8ddff26bdaf4687bc037b77ad6268f79da12c86eaf6c890265d7f0ac50003564eb032627ce6f46a360a754d2225ee78c67d090735fd09825b18ff2518bea39307b8257126f21db5b41fa5c83252d51dcbe6214aa02d8b24e625da4fb4332f8ae34249bb91d93d2908f33f53244e22dd06783921be30923fd7b4b9f84177f6f8a923a9db9146c87cfe43a3023535dc2fb75849251c6222fa1cdab190c888c11a2229e34aee803f3ff5a1d6223fc1e9f9e1fece0bfff21dee2012d9856e232d9b217bb32b84d5d61c0a6e42116545850052127e9f6d20aee525884ae46684070204585d5f30a51e0ab6821fda5747120340e476d631f6d7ae6e32d57f66765e1eff12a97382b7396602a1e8f40fe47faa7a2219f21e1e28c5a001ddd34db081dabed4594c9e24f304cf1d38b21f18d42800d31d21cc49b42db2742906910d1c4fcce611a5846bf8e3b1bda6b772e040e2572c0a1b649b9280e80356aef181aee81f6ceb52a8e275b01a784379d99db42000000
def P53 : ℕ := 0x1a0204fce4863ddd4b82d198beb6132536513507c919161b7c85375a432578918a0ba0da195e3fb43f3d182bebb0d81425d583d3e17b7d4d49a674063d4e2a174499ae1e7186143d7e016d25e2e13398a8ef03b2166145f56b40c0bef66b315f1744a3fb8b12695cf915830c0cd00e1068818b715162faca13827796842514ab011dc031167c329311441a1ce2af083f56148313da329b633647330ad631374d3c82e65923e01c121311a4f285a31176f859b12b0c509b959698a4598412525244cb3774582501d11f66a1901aa9fcdf271a119d2930b7c5e3c39cdd31146ab626c72eb56ec8a410f30ba813b750d50868510a26416acc32f32078e71054cdd61f68d7c3e5694100a611963873522e7bc60fc33516f4d953a7ce79f0f7f60019585b4318f80b0f3ef70161af7e176dda20f020e2d3632611a0f43e0ec8b8846c9807a82a33f0e9307e8ee3b64f8a7a6e0e610d19a072f99f058ff0e32d7ad2b7f64d27a7850e08760d1ddf494de87870de1f5716d8cbb4a7f7680dbf61dc588b229e001700da0c616a60ec19aa18950d862bac4968f037560a80d6f9ae967c59ca93c6c10d5d1ad7c1a7d0753f8730d4eb13c80f3dcb81f01f0d4462966c3673a7679460d3e321c7fb861e75e74c0d3c21bcecceda19c30c20d3e321c7fb861e6b55e40d4462966c3673a6151d20d4eb13c80f3dcb622ae80d5d1ad7c1a7d07298aad0d6f9ae967c59ca5ea2870d862bac4968f033574fa0da0c616a60ec195f51530dbf61dc588b2298a47560de1f5716d8cbb44730060e08760d1ddf49472953b0e32d7ad2b7f64cb0696e0e610d19a072f996daafc0e9307e8ee3b64efc350e0ec8b8846c98079e89bb80f020e2d3632610fafc600f3ef70161af7e0c4c3cc0f7f60019585b425a871a0fc33516f4d9539b1e6e1100a6119638735156aeea1054cdd61f68d7b597d9610a26416acc32f22e500210f30ba813b750c50c61c1146ab626c72eb4612530119d2930b7c5e3b1df7cc11f66a1901aa9fbb4cae012525244cb377444915e112b0c509b9596975be52d1311a4f285a31161776ae1374d3c82e65922780d9413da329b6336471b835bb1441a1ce2af083dccc55f14ab011dc031166288f6315162faca138275ea278515830c0cd00e104c97bfc15f1744a3fb8b1097fd97166145f56b40c0a0abcb616d25e2e13398a6f68195174499ae1e7185f36ea6217b7d4d49a674041b5c29182bebb0d81425b20a78618a0ba0da195e3d66605c19161b7c85375a1cd839b198beb61325364eb88c4b1a0204fce4863db3fdbc61a784379d99db422131871aee81f6ceb52a90290f31b649b9280e803589fd801bda6b772e040e27536be1c4fcce611a5846dc9e241cc49b42db2742922aedb1d38b21f18d42802865fb1dabed4594c9e250d57941e1e28c5a001ddd4e54751e8f40fe47faa7a3ac1e21eff12a97382b73ae3e461f6d7ae6e32d57f7d92231fda5747120340e5dce23204585d5f30a51e20636420aee525884ae467d407521165458500521292f96f217bb32b84d5d61d4619821dee2012d9856e364f94223fc1e9f9e1fecf34faf229e34aee803f4007a58f22fa1cdab190c889d8f9a23535dc2fb75849361ab223a9db9146c87cff4bed623fd7b4b9f84178070988244e22dd06783922b85ee249bb91d93d29090279f424e625da4fb4333078631252d51dcbe6214aaea870257126f21db5b42087fca25b18ff2518bea3a0d8c825ee78c67d090736d54c82627ce6f46a360a8289b9265d7f0ac50003571e53b268f79da12c86eb03859526bdaf4687bc037c3ffc826e810e6955c1f0052ff3270e918245aead0341570273125175ab045af4a3c2274fc0dd0d2ca6b2365d6276a5b4769d27815135cb2780ec0a4b75cba2c249027936c1bf19397d6582a727a1d5b732478b93153d327ac245d4704f4a36cac927b254d7338306631926727b46536c66c8e305b27127b254d733830663125e727ac245d4704f4a35f01827a1d5b732478b930092327936c1bf19397d63c60a2780ec0a4b75cba29f3f9276a5b4769d27814e8f0f274fc0dd0d2ca6b2046aa273125175ab045af109bd270e918245aead02ffe0926e810e6955c1f000988126bdaf4687bc037bee581268f79da12c86eafde58f265d7f0ac5000356bbc6a2627ce6f46a360a7bd4f125ee78c67d090736610b925b18ff2518bea3990201257126f21db5b420012b6252d51dcbe6214aa5a15724e625da4fb4332fde136249bb91d93d2908f83314244e22dd067839220990023fd7b4b9f84177fb723c23a9db9146c87cfe878b423535dc2fb7584929211a22fa1cdab190c888fddc1229e34aee803f3ff9367e223fc1e9f9e1fece41e4421dee2012d9856e26567f217bb32b84d5d61c39b5a21165458500521281605920aee525884ae466acea6204585d5f30a51e0d12c81fda5747120340e4998711f6d7ae6e32d57f6870dd1eff12a97382b73982ab51e8f40fe47faa7a23b5141e1e28c5a001ddd36473e1dabed4594c9e24f442891d38b21f18d42800e41721cc49b42db274290772e71c4fcce611a5846c042951bda6b772e040e257b31c1b649b9280e80356b490c1aee81f6ceb52a8e2a2a21a784379d99db42000000
def unpack (P h : ℕ) : ℤ := (((P >>> (84*h)) % 19342813113834066795298816 : ℕ):ℤ)-2*Q

def W (five : Bool) (h : ℕ) : IB×IB :=
 if five then (⟨unpack P50 h,unpack P51 h⟩,⟨unpack P52 h,unpack P53 h⟩)
 else (⟨unpack P40 h,unpack P41 h⟩,⟨unpack P42 h,unpack P43 h⟩)

open Sphere4SmallPowerTable

def checkAt (five : Bool) (h : ℕ) : Bool :=
  ((h+1 == Sphere4SmallTable.period five) ||
      decide (W five (h+1) = rotateStep (baseCos five) (baseSin five) (W five h))) &&
    (List.range 5).all (fun i =>
      decide (numeric Sphere4SmallTable.F W five false h i) &&
      decide (numeric Sphere4SmallTable.F W five true h i))

def shard (five : Bool) (b : ℕ) : Bool := (List.range 8).all fun j =>
  if 8*b+j< Sphere4SmallTable.period five then checkAt five (8*b+j) else true

theorem W0 (five : Bool) : W five 0 = rotateInit := by
  cases five <;> decide +kernel

theorem all_from_shards (five : Bool) (ok : ∀ b : Fin 36, shard five b.val=true) :
    ∀ h< Sphere4SmallTable.period five, checkAt five h=true := by
  intro h hh
  have hp : Sphere4SmallTable.period five ≤ 288 := by cases five <;> decide
  let b : Fin 36 := ⟨h/8,by omega⟩
  have hv := List.all_eq_true.mp (ok b) (h%8) (List.mem_range.mpr (by omega))
  have he : 8*(b:ℕ)+h%8=h := by dsimp [b]; omega
  simpa only [he,if_pos hh] using hv

theorem rotationWitness (five : Bool) (ok : ∀ h< Sphere4SmallTable.period five, checkAt five h=true) :
    ∀ h< Sphere4SmallTable.period five,
      (W five h).1.valid (Real.cos (h*smallδ five)) ∧
      (W five h).2.valid (Real.sin (h*smallδ five)) := by
  intro h
  induction h with
  | zero =>
    intro _
    rw [W0]
    norm_num [rotateInit,IB.valid,Q]
  | succ j ih =>
    intro hj
    have p := (Bool.and_eq_true_iff.mp (ok j (by omega))).1
    have he : j+1 ≠ Sphere4SmallTable.period five := by omega
    have ht : W five (j+1)=rotateStep (baseCos five) (baseSin five) (W five j) := by
      simpa only [beq_eq_false_iff_ne.mpr he,Bool.false_or,decide_eq_true_eq] using p
    rw [ht]
    push_cast
    rw [add_mul,one_mul]
    exact rotateStep_correct (baseCos_ok five) (baseSin_ok five) (ih (by omega)).1 (ih (by omega)).2

theorem table_signed_error_of_checks (five : Bool)
    (ok : ∀ h< Sphere4SmallTable.period five, checkAt five h=true)
    (s : Bool) (h i : ℕ) (hh : h< Sphere4SmallTable.period five) (hi : i ≤ 4) :
    |((if s then -1 else (1:ℝ))^i)*(Sphere4SmallTable.F five s h i:ℝ)
       - (1000000000000:ℝ)*(g five s (Real.cos (h*smallδ five)))^i| ≤ 2 := by
  have hw := rotationWitness five ok h hh
  have hv := (Bool.and_eq_true_iff.mp (ok h hh)).2
  have v := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hv i (List.mem_range.mpr (by omega)))
  have hp : numeric Sphere4SmallTable.F W five s h i := by
    cases s
    · exact of_decide_eq_true v.1
    · exact of_decide_eq_true v.2
  exact signed_error _ five s i _ (Real.cos_le_one _) (numeric_error _ _ five s h i hw.1 hp).1

end Sphere4SmallRotationData
end

-- Sphere4SmallRotationCheck0
section
namespace Sphere4SmallRotationData
set_option maxHeartbeats 0 in
theorem shard_false_0 : shard false 0=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_1 : shard false 1=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_2 : shard false 2=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_false_3 : shard false 3=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_4 : shard false 4=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_5 : shard false 5=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_0 : shard true 0=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_true_1 : shard true 1=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_2 : shard true 2=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_3 : shard true 3=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_4 : shard true 4=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_true_5 : shard true 5=true := by decide +kernel
end Sphere4SmallRotationData
end

-- Sphere4SmallRotationCheck1
section
namespace Sphere4SmallRotationData
set_option maxHeartbeats 0 in
theorem shard_false_6 : shard false 6=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_7 : shard false 7=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_8 : shard false 8=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_false_9 : shard false 9=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_10 : shard false 10=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_11 : shard false 11=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_6 : shard true 6=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_true_7 : shard true 7=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_8 : shard true 8=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_9 : shard true 9=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_10 : shard true 10=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_true_11 : shard true 11=true := by decide +kernel
end Sphere4SmallRotationData
end

-- Sphere4SmallRotationCheck2
section
namespace Sphere4SmallRotationData
set_option maxHeartbeats 0 in
theorem shard_false_12 : shard false 12=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_13 : shard false 13=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_14 : shard false 14=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_false_15 : shard false 15=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_16 : shard false 16=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_17 : shard false 17=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_12 : shard true 12=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_true_13 : shard true 13=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_14 : shard true 14=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_15 : shard true 15=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_16 : shard true 16=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_true_17 : shard true 17=true := by decide +kernel
end Sphere4SmallRotationData
end

-- Sphere4SmallRotationCheck3
section
namespace Sphere4SmallRotationData
set_option maxHeartbeats 0 in
theorem shard_false_18 : shard false 18=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_19 : shard false 19=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_20 : shard false 20=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_false_21 : shard false 21=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_22 : shard false 22=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_23 : shard false 23=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_18 : shard true 18=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_true_19 : shard true 19=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_20 : shard true 20=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_21 : shard true 21=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_22 : shard true 22=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_true_23 : shard true 23=true := by decide +kernel
end Sphere4SmallRotationData
end

-- Sphere4SmallRotationCheck4
section
namespace Sphere4SmallRotationData
set_option maxHeartbeats 0 in
theorem shard_false_24 : shard false 24=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_25 : shard false 25=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_26 : shard false 26=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_false_27 : shard false 27=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_28 : shard false 28=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_29 : shard false 29=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_24 : shard true 24=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_true_25 : shard true 25=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_26 : shard true 26=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_27 : shard true 27=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_28 : shard true 28=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_true_29 : shard true 29=true := by decide +kernel
end Sphere4SmallRotationData
end

-- Sphere4SmallRotationCheck5
section
namespace Sphere4SmallRotationData
set_option maxHeartbeats 0 in
theorem shard_false_30 : shard false 30=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_31 : shard false 31=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_32 : shard false 32=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_false_33 : shard false 33=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_34 : shard false 34=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_false_35 : shard false 35=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_30 : shard true 30=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_true_31 : shard true 31=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_32 : shard true 32=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_33 : shard true 33=true := by decide +kernel
set_option maxHeartbeats 0 in
theorem shard_true_34 : shard true 34=true := by decide +kernel
set_option maxHeartbeats 0 in
def shard_true_35 : shard true 35=true := by decide +kernel
end Sphere4SmallRotationData
end

-- Sphere4SmallRotationChecked
section
namespace Sphere4SmallRotationData
theorem all_checks (five : Bool) : ∀ h< Sphere4SmallTable.period five, checkAt five h=true := by
  apply all_from_shards five
  intro b
  cases five <;> fin_cases b
  · exact shard_false_0
  · exact shard_false_1
  · exact shard_false_2
  · exact shard_false_3
  · exact shard_false_4
  · exact shard_false_5
  · exact shard_false_6
  · exact shard_false_7
  · exact shard_false_8
  · exact shard_false_9
  · exact shard_false_10
  · exact shard_false_11
  · exact shard_false_12
  · exact shard_false_13
  · exact shard_false_14
  · exact shard_false_15
  · exact shard_false_16
  · exact shard_false_17
  · exact shard_false_18
  · exact shard_false_19
  · exact shard_false_20
  · exact shard_false_21
  · exact shard_false_22
  · exact shard_false_23
  · exact shard_false_24
  · exact shard_false_25
  · exact shard_false_26
  · exact shard_false_27
  · exact shard_false_28
  · exact shard_false_29
  · exact shard_false_30
  · exact shard_false_31
  · exact shard_false_32
  · exact shard_false_33
  · exact shard_false_34
  · exact shard_false_35
  · exact shard_true_0
  · exact shard_true_1
  · exact shard_true_2
  · exact shard_true_3
  · exact shard_true_4
  · exact shard_true_5
  · exact shard_true_6
  · exact shard_true_7
  · exact shard_true_8
  · exact shard_true_9
  · exact shard_true_10
  · exact shard_true_11
  · exact shard_true_12
  · exact shard_true_13
  · exact shard_true_14
  · exact shard_true_15
  · exact shard_true_16
  · exact shard_true_17
  · exact shard_true_18
  · exact shard_true_19
  · exact shard_true_20
  · exact shard_true_21
  · exact shard_true_22
  · exact shard_true_23
  · exact shard_true_24
  · exact shard_true_25
  · exact shard_true_26
  · exact shard_true_27
  · exact shard_true_28
  · exact shard_true_29
  · exact shard_true_30
  · exact shard_true_31
  · exact shard_true_32
  · exact shard_true_33
  · exact shard_true_34
  · exact shard_true_35

theorem table_signed_error (five s : Bool) (h i : ℕ) (hh : h< Sphere4SmallTable.period five) (hi : i≤4) :
    |((if s then -1 else (1:ℝ))^i)*(Sphere4SmallTable.F five s h i:ℝ) -
      (1000000000000:ℝ)*(Sphere4SmallPowerTable.g five s (Real.cos (h*Sphere4SmallRotate.smallδ five)))^i|≤2 :=
  table_signed_error_of_checks five (all_checks five) s h i hh hi
end Sphere4SmallRotationData
end

-- Sphere4TableClose
section
namespace Sphere4Conclusion

open Sphere4SmallLayers Sphere4SmallPacked Sphere4SmallTable Sphere4SmallVerifiedBridge

private theorem table_value (five s : Bool) (h : ℕ) :
    Sphere4SmallPowerTable.g five s (Real.cos ((h:ℝ)*Sphere4SmallRotate.smallδ five)) =
      gram five s h := by
  have e : (h:ℝ)*Sphere4SmallRotate.smallδ five = width five*(h:ℝ) := by
    rw [mul_comm (h:ℝ)]
    rfl
  rw [e]
  cases five <;> norm_num [Sphere4SmallPowerTable.g,Sphere4SmallPowerTable.rad,
    Sphere4SmallPowerTable.bigD,Sphere4SmallPowerTable.bigB,Sphere4SmallPowerTable.alphaN,
    Sphere4SmallPowerTable.alphaD,gram,Sphere4Small16.D]

theorem proved_table_close (five : Bool) : TableClose five := by
  intro s h hh i hi
  have e := Sphere4SmallRotationData.table_signed_error five s h i hh hi
  rw [table_value] at e
  rw [signed_eq,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  cases s <;> simpa [Sphere4Small16.Q,Sphere4D7Error.Q] using e

end Sphere4Conclusion
end

-- Sphere4SmallPayload
section
namespace Sphere4SmallWitness
open Sphere4SmallPacked Sphere4SmallStages
def zWeightH1 (b packed : Nat) (i : Nat) : Int :=
  let t := (packed >>> (b * min i 15)) % (2^b)
  if t % 2 = 0 then (t / 2 : Nat) else -((t / 2 : Nat) : Int) - 1
def w0000 : Vec := zWeightH1 11 0xc81384654d0822cb8aa50521227530d2846e4e9fb63f
def w0001 : Vec := zWeightH1 11 0xc8128c764ee80ed389b52f24a3051bd2645e539fb63f
def w0002 : Vec := zWeightH1 13 0x9c4408c36cee86c4a8908b4f0d17686f4f1306e3ad8cd9929387
def w0003 : Vec := zWeightH1 13 0x9c43c8c490f18694a9287b0f9d1a88924def05838b8e718dd387
def w0004 : Vec := zWeightH1 13 0x9c4432c248ea670aa8708d0e7d15386bcf330b03ce8b1995d387
def w0005 : Vec := zWeightH1 13 0x9c43f9c320eea6f5a9c8814f07180888ce170ac3ba8c21919387
def w0006 : Vec := zWeightH1 11 0xc8169c114a8982d28bc46f17a1f53dd705222d21163f
def w0007 : Vec := zWeightH1 11 0xc8154c264b494ed68aa49d1ba29d24d6e4f63420863f
def w0008 : Vec := zWeightH1 11 0xc81744004929c2ce8bb44715620541d845362721263f
def w0009 : Vec := zWeightH1 11 0xc816cc044a89e2d58aa44f1822952dd8e53e27a1663f
def w0010 : Vec := zWeightH1 11 0xc8175c03c829c6cc0bd44512a1fd47d8c53624a0f63f
def w0011 : Vec := zWeightH1 11 0xc816e400c989ead28ac44b15628d34d9453a2521263f
def w0012 : Vec := zWeightH1 13 0x9c44d0c19adec802a730920c7d0c5867d0731b443b8541a4d387
def w0013 : Vec := zWeightH1 13 0x9c44acc136e22809a868854cb70e88844f731c443585a9a3d387
def w0014 : Vec := zWeightH1 13 0x9c44e1c20edb6819a65891cc410a886bd0c31e04408499a4d387
def w0015 : Vec := zWeightH1 13 0x9c44e0c23ee1a852a820868c250b8881502b20c4578411abd387
def w0016 : Vec := zWeightH1 14 0xc3530d309ee19ca05d78c2c51ea3098c48f562ecd8529c2fc805b0d3
def w0017 : Vec := zWeightH1 14 0xc3530d306762829e45a522419f4b00bc5ff5a76cdc49d43f274e30d3
def w0018 : Vec := zWeightH1 11 0xc818fc1fc3ea02c88ab4010002857bdbc4ce1e1e463f
def w0019 : Vec := zWeightH1 11 0xc818fc1ec4ea22d00923f500033d71dca4ae1f1da63f
def w0020 : Vec := zWeightH1 13 0x9c44e1c15acca7a1a69879cc71045091530b1f637386d161d387
def w0021 : Vec := zWeightH1 13 0x9c44e1c0d6d3a79eaa98660cb30960acd3ab1fe32987c9481387
def w0022 : Vec := zWeightH1 13 0x9c44e1c09aca6752a9806d4cdf0f509854f71d62e188c1305387
def w0023 : Vec := zWeightH1 13 0x9c44e1c012cf0741ad48564d1114a0b755771d828889f912d387
def w0024 : Vec := zWeightH1 11 0xc818fc003f28fadf87a433204335cbdaa2fa3694b63f
def w0025 : Vec := zWeightH1 11 0xc818fc00408922ec8654332203bdc7db82d63813d63f
def w0026 : Vec := zWeightH1 13 0x9be4e1c000bf46e4ac18570d0f1e80a457031b22038bd8e89387
def w0027 : Vec := zWeightH1 13 0x9c44e1c07cc566e3afc8448d592280c0d7771c41c78c70d19387
def w0028 : Vec := zWeightH1 11 0xb798fc3039c706e88654313302a5e2cc2116600b363f
def w0029 : Vec := zWeightH1 11 0xbb18fc313c0752fb84e449380345eecf40fa5d8a563f
def w0030 : Vec := zWeightH1 14 0xa7db0d313b1b0a5a0dd5c17b21013bc83f978ee01a0000ec815d30d3
def w0031 : Vec := zWeightH1 14 0xaab30d312e9c185fe5f1c132215f3dc051d799e1920064e5415530d3
def w0032 : Vec := zWeightH1 13 0x7be4e1c260a5a486add8428b6f358054d8bec3000014403dd1eb
def w0033 : Vec := zWeightH1 13 0x8004e1c268adc4d6b16034cbe537e0735922cf400013b839d217
def w0034 : Vec := zWeightH1 11 0x9358fc193365c2e484c3314a815e06bb40005a04854d
def w0035 : Vec := zWeightH1 11 0x9998fc033626b2f303832f4d022612c2c06248860535
def w0036 : Vec := zWeightH1 11 0x8d98fc003265fee10472db4fc12e15bb401e4c84f4ff
def w0037 : Vec := zWeightH1 11 0x9198fc0034c65af00372f95181b618be601e4b04c50d
def w0038 : Vec := zWeightH1 11 0x8518fc003245aadf84b2b35340be21b6e0004a8404cd
def w0039 : Vec := zWeightH1 11 0x8c18fc01b3e622ee8332d95541a624bc00004683a4dd
def w0040 : Vec := zWeightH1 13 0x63e4e1c0a299846eaab03287a7445027db42a8e0040cc02e0e33
def w0041 : Vec := zWeightH1 13 0x67b4e1c0da9ec4c4ad582487e14600445b56b540000c602ece5f
def w0042 : Vec := zWeightH1 11 0x79d8fc02b08526dc0452655c004e36b120684a820483
def w0043 : Vec := zWeightH1 11 0x7e98fc0eb2c5caea83226f5f00f640b6803840827477
def w0044 : Vec := zWeightH1 11 0x7358fc24b0c59ad203a1e761005650b2c00032040407
def w0045 : Vec := zWeightH1 11 0x7618fc26b265e6df02a1f76300d652b540002f83c40b
def w0046 : Vec := zWeightH1 13 0x56a4e1c21296e44ca83029c5674e600e5d9a9a600508d0314c07
def w0047 : Vec := zWeightH1 13 0x58a4e1c2129b247caab81c85a54fd0295d92a1201308a829cc1f
def w0048 : Vec := zWeightH1 11 0x6c58fc27b0654ece0381ad6840066bafc034300343cd
def w0049 : Vec := zWeightH1 11 0x6e18fc25b1c576db8291c16ac06e6bb120483002b3d3
def w0050 : Vec := zWeightH1 13 0x52a4e1c1fa940400a7882784e353d0009e9690e042098824cba1
def w0051 : Vec := zWeightH1 13 0x5224e1c1729de404ab3827456f55f0001f028ea05d0a28158bcb
def w0052 : Vec := zWeightH1 13 0x50d4e1c20e93a3f2a6e82604a15560001f228f004c092021cb55
def w0053 : Vec := zWeightH1 13 0x5084e1c17a9aa3dfaa282245075810001f5a8b00720a28148b87
def w0054 : Vec := zWeightH1 13 0x4db4e1c2de94640ca4f01f038f58c000204290c02606d036ca67
def w0055 : Vec := zWeightH1 13 0x4e94e1c1a29a63d5a9882104b959c0001ff28960770990130b2d
def w0056 : Vec := zWeightH1 11 0x6158fc3bafc522b882710b734002a0ade0342084733b
def w0057 : Vec := zWeightH1 11 0x61d8fc26b124d6ce02314f7700029eab80982c821367
def w0058 : Vec := zWeightH1 13 0x49b4e1c3329583f6a2a81a42a75ca00021b68e002905a03f0999
def w0059 : Vec := zWeightH1 13 0x4aa4e1c29e9c43f5a69819835d5ea00021c28c604d06c82c89fd
def w0060 : Vec := zWeightH1 11 0x5cd8fc45b00512ab81f0b7788002bfad80281985b2f5
def w0061 : Vec := zWeightH1 11 0x5bd8fc36b204debe01c0e17c0002c2ab80681f841307
def w0062 : Vec := zWeightH1 13 0x4614e1c39e97c3eba0381501ab60b000235e8d001a04004ec8b3
def w0063 : Vec := zWeightH1 13 0x4734e1c2d29cc3d4a44814c285628000232689605705f834c947
def w0064 : Vec := zWeightH1 14 0x553b0d313858184e9d32805c02a57bc8000b61562001201f01c69477
def w0065 : Vec := zWeightH1 14 0x54bb0d30fc58c84b2d57205304237e10000b51550404c82b815e9545
def w0066 : Vec := zWeightH1 13 0x4124e1c3f69c03cb9ca010005f642000253a894000024868c7a1
def w0067 : Vec := zWeightH1 13 0x4214e1c3a6a303e2a0600f80f566b00025768a601e03085887ed
def w0068 : Vec := zWeightH1 14 0x4f330d313fd90c4b0d15605e000b8028054bfbd544000014422c123f
def w0069 : Vec := zWeightH1 14 0x4f830d312859b84b1d32403c80bf83a0000c04d52802401741f41277
def w0070 : Vec := zWeightH1 16 0x4b7ac34f0faf66664259453e08b2000082f80554c34f4c76031808cc2126490b
def w0071 : Vec := zWeightH1 16 0x4dbcc34f1279681249bd49aa043c000084520088c34f538801ec05ae214047b7
def w0072 : Vec := zWeightH1 11 0x4c98fc31b483e69002d01f8600eb1fa4e0741c071275
def w0073 : Vec := zWeightH1 11 0x4dd8fc3cb504469381500587403b1fa7c04c1287f255
def w0074 : Vec := zWeightH1 11 0x4cd8fc2bb3c3ba8f82c02786c0e31fa400901e868279
def w0075 : Vec := zWeightH1 11 0x4c58fc16b5c36aa683306d8a813b1fa0e0e8298442a5
def w0076 : Vec := zWeightH1 11 0x4d58fc2ab2e3aa8e02702b8780c31fa4409c1e062277
def w0077 : Vec := zWeightH1 11 0x4d18fc16b50362a483006f8ac11b1fa160f02903f2a5
def w0078 : Vec := zWeightH1 11 0x4e98fc2db1c3b28b8200258800931fa520a01c060271
def w0079 : Vec := zWeightH1 11 0x4d98fc1ab44372a082b0678a40e31fa260e82704029f
def w0080 : Vec := zWeightH1 13 0x3df4e1c21a9a82dd9b6019c0ad6a4018a70e75209506203fc7d1
def w0081 : Vec := zWeightH1 13 0x3d64e1c106a1629c9ff82281956cf02ca70e6a80d90868230867
def w0082 : Vec := zWeightH1 13 0x3eb4e1c2369802e59aa815009d6a100da70e78209305d03fc7bf
def w0083 : Vec := zWeightH1 13 0x3e14e1c1169e629a9f981dc18d6d7025270e6c40dc0810214853
def w0084 : Vec := zWeightH1 13 0x3f84e1c26694c2f099d80d80756a6000270e7c008e053042079b
def w0085 : Vec := zWeightH1 13 0x3f24e1c1929a22be9de01141256d400ca70e73c0c406c02b8801
def w0086 : Vec := zWeightH1 11 0x5218fc2daee3aa8601002f8940031fa760cc1b84b273
def w0087 : Vec := zWeightH1 11 0x5198fc25b043929500d04d8c40031fa620f41f03b281
def w0088 : Vec := zWeightH1 11 0x52d8fc29ae6392880100418a40031fa700ec1e03d27d
def w0089 : Vec := zWeightH1 11 0x5258fc22afa37a9680b0578d80031fa5c1041f833285
def w0090 : Vec := zWeightH1 11 0x5358fc27ade37e8980f04d8b40031fa6e0fc1f034283
def w0091 : Vec := zWeightH1 11 0x5358fc1eaf03669900c06b8e80031fa5c12422024291
def w0092 : Vec := zWeightH1 13 0x43b4e1c2828aa2f69a080000b56e800e670e83c0cf06282e07dd
def w0093 : Vec := zWeightH1 13 0x4274e1c18a90c2af9e0006816d707000270e7860f20700190825
def w0094 : Vec := zWeightH1 13 0x45a4e1c27e8862fe9b080000f970e004670e85e0f20780254837
def w0095 : Vec := zWeightH1 13 0x44b4e1c1de8cc2d09e30000165730002670e7e810e07c8168851
def w0096 : Vec := zWeightH1 11 0x5bd8fc2eaa03c28f80006f91400311aac1803181a2d1
def w0097 : Vec := zWeightH1 11 0x59d8fc25aca3aa9a80007f93c0071fa981702c8172bb
def w0098 : Vec := zWeightH1 13 0x4d54e1c42a75038c988826a01b744030e5da9f211008d83b4887
def w0099 : Vec := zWeightH1 13 0x4c34e1c3627be35c9c4020a0bf76b025662296e13009582788b5
def w0100 : Vec := zWeightH1 13 0x5004e1c46e6aa394982034200073b040e486a2212309d03d88dd
def w0101 : Vec := zWeightH1 13 0x4fe4e1c4666f63a09a303ae000775046e506a3012509283f08af
def w0102 : Vec := zWeightH1 13 0x51b4e1c47663438398703b6000747043638ea1213f0af03b8931
def w0103 : Vec := zWeightH1 13 0x5114e1c46a6a63949a603f200077d045e466a221350a003ec8eb
def w0104 : Vec := zWeightH1 13 0x52b4e1c48a61438c98583de000751045637aa341510ba839895b
def w0105 : Vec := zWeightH1 13 0x5234e1c48267839b9a5842600078b048e436a421500af03ac921
def w0106 : Vec := zWeightH1 14 0x696b0d3178cede4854f701424000954829db1ada081cd880210f9801
def w0107 : Vec := zWeightH1 14 0x68730d3172cfb2492d06c15f400097e8307b42da1a1c307601141759
def w0108 : Vec := zWeightH1 11 0x6d58fc629e04b27e8548009a014ed8b621e44504631f
def w0109 : Vec := zWeightH1 11 0x6c58fc5d9ea4968685e8009bc18ed4b501e04084830f
def w0110 : Vec := zWeightH1 11 0x7098fc5c9a046a7c8658009841a6b2b4c2044a048341
def w0111 : Vec := zWeightH1 11 0x7058fc5e9c2492870698009d41a6c4b5a20848048333
def w0112 : Vec := zWeightH1 13 0x57d4e1c48e51637298484f600076e05261bea4e1920e78384a2b
def w0113 : Vec := zWeightH1 13 0x57a4e1c4a25803919a5852e0007af052e29aa7a1970e20388a03
def w0114 : Vec := zWeightH1 13 0x5df4e1c4a244236898f05fa0007990546036a821a71060474ae5
def w0115 : Vec := zWeightH1 13 0x5cb4e1c4d64ee39a9b405e20007f105061daac61ba0ff83fca9f
def w0116 : Vec := zWeightH1 11 0x8318fc6693449a8908b800a7817694b9e25c6086f3bd
def w0117 : Vec := zWeightH1 11 0x8418fc679484b295091800ad41669bba626c610723bf
def w0118 : Vec := zWeightH1 15 0xa185869c5b2881240b6a0e8b5b8000c01005be404bc9628bc7e00e3447cb
def w0119 : Vec := zWeightH1 15 0x9d05869c58e89603f8aa898b738000bf6408b63cfba8a28607908d86464d
def w0120 : Vec := zWeightH1 11 0xabd8fc9a85a54e68918924c802e66ecc6180579983d5
def w0121 : Vec := zWeightH1 11 0xa918fca286456e6692b954c8037e6ecce1484c1ac3a1
def w0122 : Vec := zWeightH1 13 0x8644e1c78e1184259460db63909c4091de6aeec12c11193e8bfd
def w0123 : Vec := zWeightH1 13 0x83f4e1c7fa13a43f9400ea242a9c40af5e6af041010ee14e8b57
def w0124 : Vec := zWeightH1 13 0x8ef4e1caf2000522859141e7ce9c41405f2724400006b1ee4943
def w0125 : Vec := zWeightH1 13 0x8d44e1ca9a0004f6880143e79e9c41415e2f1b00000671e9094f
def w0126 : Vec := zWeightH1 13 0x9c44e1c80a22f3e58d6145259a9c4114581f03c01e0af9f34be7
def w0127 : Vec := zWeightH1 13 0x9b64e1c76223739e91214125069c410756caf680360be9e28c59
def w0128 : Vec := zWeightH1 13 0x4e1c0002a01100f7054c03d1500a98636879000088007a879
def w0129 : Vec := zWeightH1 13 0x4e1c00026c1260ef84a8012136095049e8d700009300248d7
def w0130 : Vec := zWeightH1 11 0x18fc000f61345886501d1ec32897a990002680ea99
def w0131 : Vec := zWeightH1 11 0x18fc000e6150560580031cc2c077ab70002a001ab7
def w0132 : Vec := zWeightH1 11 0x18fc001c0000a58430933802191f9e9000000499e9
def w0133 : Vec := zWeightH1 11 0x18fc001c2000aa0330833841990a9f7000000419f7
def w0134 : Vec := zWeightH1 18 0x3d08f00001dd8c2590eb81805378c4d77763014de9e1fc79890000096433135c7989
def w0135 : Vec := zWeightH1 18 0x3d08f00001f1ba29806e13601aa4c76b7c6e806a99ebcc6edf00000a60131dac6edf
def w0136 : Vec := zWeightH1 11 0x18fc003081df15810133610082098c50003bc998c5
def w0137 : Vec := zWeightH1 11 0x178fc003342032b800137674012118c30004349f8ad
def w0138 : Vec := zWeightH1 11 0x18fc0032c1cb1382511f65812a2b8c70003948f8c7
def w0139 : Vec := zWeightH1 11 0x18fc0034e2072681112f69c08a2f8b300040c978b3
def w0140 : Vec := zWeightH1 11 0x18fc003381c30f02c1176701623d8c30003848b8c3
def w0141 : Vec := zWeightH1 11 0x18fc003561f31e81811b6ac0c2408af0003e48d8af
def w0142 : Vec := zWeightH1 11 0x18fc0034e1b30a83810169c1c2548c1000364808c1
def w0143 : Vec := zWeightH1 11 0x18fc003721e31b0261056e41325b8b10003c4828b1
def w0144 : Vec := zWeightH1 11 0x18fc0035c1a30283d0e96b81ea688bd000344748bd
def w0145 : Vec := zWeightH1 11 0x18fc003781cf1102a0ed6f01526c8ab00039c768ab
def w0146 : Vec := zWeightH1 13 0x4e1c000a7e146b2803002db53f0601e262510000a345b6251
def w0147 : Vec := zWeightH1 13 0x4e1c000ada16bb5502102e756d0421e562190000b5c5ce219
def w0148 : Vec := zWeightH1 13 0x4e1c000aa612fb01032c2535530659f32247000097c4a6247
def w0149 : Vec := zWeightH1 13 0x4e1c000b0815db39826029358404c1f662090000aec526209
def w0150 : Vec := zWeightH1 11 0x18fc0037e186f60490b56fc24a908b500030c5a8b5
def w0151 : Vec := zWeightH1 11 0x18fc003981af040370bb7301ba928a500035c5d8a5
def w0152 : Vec := zWeightH1 13 0x4e1c000aec131b00038c237576071a016237000098c46e237
def w0153 : Vec := zWeightH1 13 0x4e1c000b38150b2c02ac24759c055a0262090000a8448e209
def w0154 : Vec := zWeightH1 13 0x4e1c000b1e11fae503d81d558f07b212a22d00008fc3aa22d
def w0155 : Vec := zWeightH1 13 0x4e1c000b74142b0e02f81e15ba05f215a1f50000a143c21f5
def w0156 : Vec := zWeightH1 11 0x18fc003a215ee80540797442a2b88af0002bc3c8af
def w0157 : Vec := zWeightH1 11 0x18fc003bc18af504307d77821abc89d0003143e89d
def w0158 : Vec := zWeightH1 11 0x18fc003b614ee285a05976c2d2cb8ad00029c2c8ad
def w0159 : Vec := zWeightH1 11 0x18fc003d2186f484c0717a4262ce89b00030c3889b
def w0160 : Vec := zWeightH1 11 0x18fc003d013ad885f02d7a02fae98a3000274168a3
def w0161 : Vec := zWeightH1 11 0x18fc003ea166e484f0317d427aed8910002cc18891
def w0162 : Vec := zWeightH1 13 0x4e1c000bfe0eba8504840295ff090a5061e9000075c0521e9
def w0163 : Vec := zWeightH1 13 0x4e1c000c4e117abc03e408162707ca5221b300008bc1021b3
def w0164 : Vec := zWeightH1 11 0x18fc003d612ace85c00d7ac2e2f589b0002540689b
def w0165 : Vec := zWeightH1 11 0x18fc003f0166e00500297e0282f888b0002cc1488b
def w0166 : Vec := zWeightH1 15 0x1869c0003e00115abed0603023c7c00301b06988c5000022b411e08c5
def w0167 : Vec := zWeightH1 15 0x1869c000401a14a2d1e858c009280342c630d387cd0000294404907cd
def w0168 : Vec := zWeightH1 13 0x4e1c0d4c9208da73059c0006490b3a70e243035046c000243
def w0169 : Vec := zWeightH1 13 0x4e1c0b8cc00b6a8e849c000660093a70e1fd02e05b40001fd
def w0170 : Vec := zWeightH1 13 0x4e1c164c7c04aa5e85ac00063e0b5a70e2990590254000299
def w0171 : Vec := zWeightH1 13 0x4e1c148cb006da7d84d400065809aa70e25f052036c00025f
def w0172 : Vec := zWeightH1 11 0x18fc2a3fc000bf87a00d7f83d31f8f70a8000068f7
def w0173 : Vec := zWeightH1 11 0x18fc33416000d307403d82c3a31f8fd0cc0001e8fd
def w0174 : Vec := zWeightH1 11 0x18fc263e8000b207300c7d039b1f8eb098000060eb
def w0175 : Vec := zWeightH1 11 0x18fc2a400000c106d00380036b1f8ef0a8000018ef
def w0176 : Vec := zWeightH1 11 0x18fc313e2058ae07c0007c43e31f9090c40b000109
def w0177 : Vec := zWeightH1 11 0x18fc333f4048b786f0007e837b1f9030cc09000103
def w0178 : Vec := zWeightH1 11 0x18fc2f3dc050ab07c0007b83e31f9030bc0a000103
def w0179 : Vec := zWeightH1 11 0x18fc373f005cb70720137e03931f9090dc0b809909
def w0180 : Vec := zWeightH1 11 0x18fc303d204ca58770017a43bb1f8fd0c0098008fd
def w0181 : Vec := zWeightH1 11 0x18fc443f0098bb87c0417e03e31f92511013020925
def w0182 : Vec := zWeightH1 11 0x18fc2e3cc044a20760007983b31f8f70b8088000f7
def w0183 : Vec := zWeightH1 11 0x18fc373e0058af8700197c03831f9010dc0b00c901
def w0184 : Vec := zWeightH1 11 0x18fc323c6054a007600d78c3b31f8f90c80a8068f9
def w0185 : Vec := zWeightH1 11 0x18fc433e2090b40790457c43cb1f91b10c1202291b
def w0186 : Vec := zWeightH1 14 0x30d30cb9d6e05e13861df00db75b877cc34c7cd0cb8178036c7cd
def w0187 : Vec := zWeightH1 14 0x30d310b9e3e09515f41e9028378f87a4c34c8c510b82540a0c8c5
def w0188 : Vec := zWeightH1 11 0x18fc433ca0a4a78880537944431f92110c14829921
def w0189 : Vec := zWeightH1 11 0x18fc533e40dcbb08b0877c845b1f93f14c1b84393f
def w0190 : Vec := zWeightH1 13 0x4e1c2c0bac05a1e906200955d60c4270e3270b002d012a327
def w0191 : Vec := zWeightH1 13 0x4e1c39cc0208a22b86601536010cc270e3990e704502a6399
def w0192 : Vec := zWeightH1 13 0x4e1c2d0b9a05b1dc060409b5cd0c0a70e3170b402d8136317
def w0193 : Vec := zWeightH1 13 0x4e1c37cbe807f21786241355f40c4a70e36d0df03f826a36d
def w0194 : Vec := zWeightH1 11 0x18fc363b0064938790277603cb1f8f10d80c8138f1
def w0195 : Vec := zWeightH1 11 0x18fc413c4084a307604b7883b31f90110410825901
def w0196 : Vec := zWeightH1 11 0x18fc2b3a20348806d00074436b1f8d10ac068000d1
def w0197 : Vec := zWeightH1 11 0x18fc3a3ba0649a8700317743831f8ed0e80c8188ed
def w0198 : Vec := zWeightH1 13 0x4e1c27cb600431ad85a804f5b00b5270e2b509f021809e2b5
def w0199 : Vec := zWeightH1 13 0x4e1c338bac06b1eb05d80fd5d60bb270e3170ce03581fa317
def w0200 : Vec := zWeightH1 11 0x18fc2c39c0388106d00073836b1f8c70b0070000c7
def w0201 : Vec := zWeightH1 11 0x18fc3d3b60749707504176c3ab1f8ed0f40e8208ed
def w0202 : Vec := zWeightH1 11 0x18fc2d39803c7d86d00073036b1f8c30b4078000c3
def w0203 : Vec := zWeightH1 11 0x18fc323a80448b06901575034b1f8cd0c80880a8cd
def w0204 : Vec := zWeightH1 11 0x18fc2f3940407a06c0007283631f8bd0bc080000bd
def w0205 : Vec := zWeightH1 11 0x18fc2f3a0030828620007403131f8b70bc060000b7
def w0206 : Vec := zWeightH1 11 0x18fc303900447686b0007243631f8b90c0088000b7
def w0207 : Vec := zWeightH1 11 0x18fc3039c0347e86100073c3131f8b30c0068000b1
def w0208 : Vec := zWeightH1 13 0x4e1c1a0af000013b044c0ce578089a70e1a5068000019c1a5
def w0209 : Vec := zWeightH1 13 0x4e1c26cb4002d17f84bc0005a0097a70e21f09b016800021f
def w0210 : Vec := zWeightH1 13 0xce1c1b0ade00012904140de571084270e18706b00001c4181
def w0211 : Vec := zWeightH1 13 0x1ce1c1d8b0c00014b83d40b258807ba70e195077000016418d
def w0212 : Vec := zWeightH1 11 0x18fc233760005985004e6ec2831f87108c00027071
def w0213 : Vec := zWeightH1 11 0x18fc263860006584d03e70c26b1f8770980001f077
def w0214 : Vec := zWeightH1 14 0x370d308c1ae00000a6412f027e6ba84cac34c34708d000009f832b
def w0215 : Vec := zWeightH1 14 0x2f0d30979b560000bca12102086d80492c34c3750988000082035d
def w0216 : Vec := zWeightH1 11 0x18fc1b3660264984307a6cc21b1f84b06c04c3d04b
def w0217 : Vec := zWeightH1 11 0x18fc2537a00a590440546f42231f85d0940142a05d
def w0218 : Vec := zWeightH1 13 0x1ce1c010a4008088581582f452302ca70e02400603ec5ec028
def w0219 : Vec := zWeightH1 13 0xce1c048a7407a8af01542ac53c02ba70e00001403ac558000
def w0220 : Vec := zWeightH1 13 0x4e1c000a2e08786f8110326517022270e058000043c64c058
def w0221 : Vec := zWeightH1 13 0x2ce1c000a5808d88e80dc31452b01b270e04a003046c610052
def w0222 : Vec := zWeightH1 11 0x38fc0033c0aa2001410667c0ab1f82000015483024
def w0223 : Vec := zWeightH1 11 0x38fc003480ba2780c10469406b1f82400017483028
def w0224 : Vec := zWeightH1 13 0x2ce1c000a0008784800b835a503019270e09400004546b40a4
def w0225 : Vec := zWeightH1 13 0x2ce1c000a26092861006035051600ea70e09a00004946a80a8
def w0226 : Vec := zWeightH1 11 0x18fc003300b21200b11a66005b1f83c0001648d03c
def w0227 : Vec := zWeightH1 11 0x18fc0033c0be1a00511867802b1f83c00017c8c03c
def w0228 : Vec := zWeightH1 15 0x4f869c000316c0aee0dc8089117a632405430d383e4000015c48cc0436
def w0229 : Vec := zWeightH1 15 0x13869c00032300bc214d801d11806468010b0d3843c000017948c00452
def w0230 : Vec := zWeightH1 11 0x18fc0030c09e0700212e6180130983e00013c9703e
def w0231 : Vec := zWeightH1 11 0x18fc003320be118001246640031f84c00017c9204c
def w0232 : Vec := zWeightH1 13 0x4e1c00098807d816001c3ac4c4003a5fe0c400003ec7580c4
def w0233 : Vec := zWeightH1 13 0x4e1c0009fe09683700003904ff000270e0f000004b47200f0
def w0234 : Vec := zWeightH1 11 0x18fc002f608e018001345ec002fa83a00011c9a03a
def w0235 : Vec := zWeightH1 11 0x18fc0030c0a60900793261803f0384600014c99046
def w0236 : Vec := zWeightH1 13 0x4ce1c0288d604e800001a3ae46f00063c606000e024475c06c
def w0237 : Vec := zWeightH1 13 0x4e1c00096807c814806a3c84b400d655e0d400003e47900d4
def w0238 : Vec := zWeightH1 13 0x4e1c068880028800000638e440000e27601601a014471c016
def w0239 : Vec := zWeightH1 13 0x4e1c0008ec06580400c63ec476018e3c20a2000032c7d80a2
def w0240 : Vec := zWeightH1 14 0x30d302c9486010400000008a45220000a6d406f02d003d2288071
def w0241 : Vec := zWeightH1 14 0x9f0d300b9534053c00004949ac55300ffab0c0a200c815526c80f0
def w0242 : Vec := zWeightH1 14 0x30d30359448000000000588705120016a5040b1035800021c00b1
def w0243 : Vec := zWeightH1 14 0x30d301614940354000043497e525010da5f403001600d525f8030
def w0244 : Vec := zWeightH1 11 0x18fc0d29400001c00118528002a18130340008c013
def w0245 : Vec := zWeightH1 11 0x78fc072900220001193252407e9680b02003499005
def w0246 : Vec := zWeightH1 11 0x18fc1424e05c0140010849c0025d8510500b884051
def w0247 : Vec := zWeightH1 11 0x18fc0d2640240000f9244c807e6c83103404892031
def w0248 : Vec := zWeightH1 13 0x7ce1c1305e20a700000463202f7004587222b0500558640211
def w0249 : Vec := zWeightH1 13 0x8ce1c0cc626076000012638a318020592e1bb03403a0720197
def w0250 : Vec := zWeightH1 11 0xb8fc181e20d8000059003cc015f48b10641b8800a9
def w0251 : Vec := zWeightH1 11 0xb8fc101f8098000179223f80a60388d04012892081
def w0252 : Vec := zWeightH1 10 0x26c26096050000014125800745162601450516
def w0253 : Vec := zWeightH1 9 0x7d0183100130006f18801c00006000de00
def w0254 : Vec := zWeightH1 9 0x470803c05000088b1e0117272200291672
def w0255 : Vec := zWeightH1 8 0xc80613001e002d13005a0006002d00
def w0256 : Vec := zWeightH1 10 0x310258980002a0b17b2602c70526258005ed26
def w0257 : Vec := zWeightH1 9 0x7e81c3100128007118801bc0207000e202
def w0258 : Vec := zWeightH1 11 0x192093126000158362fb24c1b1aea3e24c0017da3e
def w0259 : Vec := zWeightH1 10 0x3fa0706100096004e5184016e8060700039406
def w0260 : Vec := zWeightH1 11 0x1a90971280001683d3192501e9aca4625c0018ca46
def w0261 : Vec := zWeightH1 11 0x10080e061000258008e70c2004dd00803800073808
def w0262 : Vec := zWeightH1 13 0x68b891846e0000568420c1d23708419c28cc246000183a8cc
def w0263 : Vec := zWeightH1 13 0x40680f018700009780163ad0c3802cdcc02803c000075a028
def w0264 : Vec := zWeightH1 10 0x2d10011765341a30ae45e8c16e1d001942ba1d
def w0265 : Vec := zWeightH1 10 0x3aa000ee60f10a0cb33ba83439ce001832cdce
def w0266 : Vec := zWeightH1 8 0xb3004564cfa22c45a2178700642c87
def w0267 : Vec := zWeightH1 8 0xea003c61c4a12d3ca1447400612d74
def w0268 : Vec := zWeightH1 5 0x5c07666863d031030d1
def w0269 : Vec := zWeightH1 5 0x78085ea6544d0e02cae
def w0270 : Vec := zWeightH1 7 0x15c01355464122720abb00a893b
def w0271 : Vec := zWeightH1 7 0x1400124311d8d24ecf2600846a6
def w0272 : Vec := zWeightH1 8 0xdb003368cdb62c33b6379700682c97
def w0273 : Vec := zWeightH1 8 0xca002c53aa95232c954e6000532360
def w0274 : Vec := zWeightH1 8 0xf1002162c1ba2a21ba559700622a97
def w0275 : Vec := zWeightH1 8 0xbc00264b9c8f1f268f5258004b1f58
def w0276 : Vec := zWeightH1 11 0x12bc000002ecbf5900c6000c8135a650005d863265
def w0277 : Vec := zWeightH1 11 0x1274000002ecb9d900ba000c812aa6b0005d85d26b
def w0278 : Vec := zWeightH1 7 0x1b81950076e372b70d940601b94
def w0279 : Vec := zWeightH1 10 0x2060402f0004c004750bc0137006040001d406
def w0280 : Vec := zWeightH1 7 0x1e029900872393390a920a01c92
def w0281 : Vec := zWeightH1 10 0x2100482f0004c00c790bc033600a048001e40a
def w0282 : Vec := zWeightH1 8 0xf009350043c67335c6292209007322
def w0283 : Vec := zWeightH1 11 0x10881105f000258028f30be014d901204400079812
def w0284 : Vec := zWeightH1 6 0x3404b00fa972ea1460405c6
def w0285 : Vec := zWeightH1 8 0xd80811001e01311101560608003106
def w0286 : Vec := zWeightH1 8 0x84051f00256a3b1f6a0f1205003b12
def w0287 : Vec := zWeightH1 10 0x21c0502f0004c00c7d0bc033600e050001f40e
def w0288 : Vec := zWeightH1 9 0x4181a3d0012da4771eb483e2206800ee22
def w0289 : Vec := zWeightH1 11 0x10d81305d000260038fd0ba01cd701a04c0007e81a
def w0290 : Vec := zWeightH1 8 0x8e0723002b6e3b236e0b1207003b12
def w0291 : Vec := zWeightH1 10 0x2280402d01456000830b400358120400520c12
def w0292 : Vec := zWeightH1 9 0x4781e450015dbc7922b782a2207800f222
def w0293 : Vec := zWeightH1 11 0x11481005901a2a8001090b2000d702404003484824
def w0294 : Vec := zWeightH1 8 0x91007564e7902075901a5d0064205d
def w0295 : Vec := zWeightH1 11 0x11801005701e2b80010f0ae000d502c04003c8782c
def w0296 : Vec := zWeightH1 9 0x48c00e96373e444074c886cb90031880b9
def w0297 : Vec := zWeightH1 12 0x8c00420b102115e00021f0b100035405604202121f056
def w0298 : Vec := zWeightH1 8 0x95007d6af59a227d9a2063006a2263
def w0299 : Vec := zWeightH1 11 0x12081105502e2e80011d0aa000d203a04405c8e83a
def w0300 : Vec := zWeightH1 7 0x13404171fe812834093500e0935
def w0301 : Vec := zWeightH1 10 0x24a0482903460000930a400340220480d24c22
def w0302 : Vec := zWeightH1 9 0x27c00893b42d4c2644a985471001d84c71
def w0303 : Vec := zWeightH1 11 0x12981104f0423180012d09e000cd04c0440849684c
def w0304 : Vec := zWeightH1 11 0xa04002293b10c54d09a452a68531c90007604d1c9
def w0305 : Vec := zWeightH1 13 0x4a6011013d0448c580004b709e8000cd812e044022496e12e
def w0306 : Vec := zWeightH1 9 0x294008f3e45d5c2847ab85879001f05079
def w0307 : Vec := zWeightH1 11 0x13201104b0563480013b096000ca05c0440ac9d85c
def w0308 : Vec := zWeightH1 10 0x153001233f2375985048d66168f9000fc140f9
def w0309 : Vec := zWeightH1 12 0x99604209305b1a80002790930003260bc04205b2790bc
def w0310 : Vec := zWeightH1 10 0x1550012b40a455b0544ad6c180ff00102150ff
def w0311 : Vec := zWeightH1 12 0x9a40420930631b20002830930003280c40420632830c4
def w0312 : Vec := zWeightH1 12 0x6e30005f1524b8d74e1a85f174e1e652f0005241a852f
def w0313 : Vec := zWeightH1 14 0x310e05282c508c48c40000ceb0b140003e50444052823133ac444
def w0314 : Vec := zWeightH1 8 0x47006958b76c1e696c4a6100581e61
def w0315 : Vec := zWeightH1 8 0xca0005193815310515482200193122
def w0316 : Vec := zWeightH1 10 0x171001e76935d8388a79e0e539dd001a4229dd
def w0317 : Vec := zWeightH1 10 0x3b40000024d3823ce70008f508b40009339cb4
def w0318 : Vec := zWeightH1 12 0x5e5000709636ca77fa2007097fa490737000636200737
def w0319 : Vec := zWeightH1 12 0xb5000003821d50031f28b03831f4f423a00021d28b23a
def w0320 : Vec := zWeightH1 14 0x33f500006ca0e5020e1f3806e1b287ce4f04d37000039401b8d37
def w0321 : Vec := zWeightH1 13 0x7c7017ca831b1971df86000541bf0ecccd2805f0d8c000d28
def w0322 : Vec := zWeightH1 12 0xa6300015c0b806a19001615c1903f32a30000b80162a3
def w0323 : Vec := zWeightH1 11 0x18e01321915a49d93800432c9e3d2a204c2b4002a2
def w0324 : Vec := zWeightH1 11 0x148c000b80b80a0670181703390594d0001700c14d
def w0325 : Vec := zWeightH1 10 0x3800010f1fc715fc1743d7f931720007f05d72
def w0326 : Vec := zWeightH1 12 0xa470001720b805219c03017219c41729b0000b803029b
def w0327 : Vec := zWeightH1 11 0x1c080021f1fa3957e82d43ebf64b2e40003f416ae4
def w0328 : Vec := zWeightH1 11 0x143c000c80b40706d0261903691294700016813147
def w0329 : Vec := zWeightH1 10 0x3c00b91112c5d5cc5744573951520b84b15d52
def w0330 : Vec := zWeightH1 12 0xa1d0001900b60381b404e1901b444928d0000b604e28d
def w0331 : Vec := zWeightH1 11 0x1e002d22512a2f5738af44ab9e542a20b425457aa2
def w0332 : Vec := zWeightH1 11 0x140c000d40ac040700301a83811d93d0001581813d
def w0333 : Vec := zWeightH1 10 0x3d40011321c4d5a43d44d6997174000870f574
def w0334 : Vec := zWeightH1 12 0x9c90001c00a60061d00761c01d049d2650000a6076265
def w0335 : Vec := zWeightH1 11 0x1fa00022522e23d6389544ab1e5c2ee00045c4aaee
def w0336 : Vec := zWeightH1 12 0x9bf0001ca0aa0001d60821ca1d64a92630000aa082263
def w0337 : Vec := zWeightH1 12 0x81000022911f07f2c10a72292c14c22f200011f0a72f2
def w0338 : Vec := zWeightH1 15 0x1853c2058ce800001a70a100ce819d0508137491e30816000067411e3
def w0339 : Vec := zWeightH1 14 0x210c000122b0f5c45e51747bb48ad45da7d831e00003d71eec31e
def w0340 : Vec := zWeightH1 11 0x1374198a6000150810a614c408f88e3066000530e3
def w0341 : Vec := zWeightH1 10 0x1a8000e70c43840c6139d03868280003118428
def w0342 : Vec := zWeightH1 13 0x4dd419e294000054880c29414a1018f8e3930678000528393
def w0343 : Vec := zWeightH1 12 0x69c0003a10c30e041118b3a14118640a00000c318b0a0
def w0344 : Vec := zWeightH1 12 0x9ad05912c0000f421e11a12c21e3a31d305900011a1d3
def w0345 : Vec := zWeightH1 10 0x1ce02567000706bc1759dafe80550240005c55
def w0346 : Vec := zWeightH1 11 0x135c158940002108a088128450e48eb056000440eb
def w0347 : Vec := zWeightH1 9 0x4b80acf00051de0067bbffc1b02800001b
def w0348 : Vec := zWeightH1 15 0x183941b88b8000002900abf0aae170055f91e9927506e200005571275
def w0349 : Vec := zWeightH1 14 0x179001f5049000017e4afc00041252bf9f7823701f40000000237
def w0350 : Vec := zWeightH1 14 0x3067068458200005ce2c184fa1608b06455c959068400013e8959
def w0351 : Vec := zWeightH1 13 0x242000079f08306d90a600a3cfa14e7502f700004180142f7
def w0352 : Vec := zWeightH1 11 0x14bc2929b6418fd9015a536c8007af50a4c80ad2f5
def w0353 : Vec := zWeightH1 11 0x16342528d6418fd9017851ac8015b09094c80bc309
def w0354 : Vec := zWeightH1 13 0x49a41787eb4e24e1d3885083f5a7101629c305e2710a109c3
def w0355 : Vec := zWeightH1 13 0x48e41987d94e24e1d3884fa3eca71016a9c306627109f49c3
def w0356 : Vec := zWeightH1 11 0x17142327d6418fd901944fac801db1f08cc80ca31f
def w0357 : Vec := zWeightH1 11 0x16c4252796418fd901904f2c801bb1f094c80c831f
def w0358 : Vec := zWeightH1 11 0x167c262776418fd9018e4eec8019b1f098c80c731f
def w0359 : Vec := zWeightH1 11 0x167c2726f6398fd901904dec801cb1f09cc70c831f
def w0360 : Vec := zWeightH1 11 0x17241c26d6158fd901b64dac801bb1f070c28db31f
def w0361 : Vec := zWeightH1 13 0x4e1c0447814804e1d38864e3c0a7101929c30112400c9c9c3
def w0362 : Vec := zWeightH1 11 0x18fc032635b98fd9020e4c6c801db1f00cb710731f
def w0363 : Vec := zWeightH1 11 0x18fc012615ad8fd902164c2c801cb1f004b590b31f
def w0364 : Vec := zWeightH1 17 0x61a7c03d891ad588961a7d86a0821848d6b0d402426c34f00f62c4490430c34f
def w0365 : Vec := zWeightH1 13 0x4e1c0087474634e1d3886a43a3a71019e9c30022318d489c3
def w0366 : Vec := zWeightH1 13 0x4e1c00073745d4e1d3886b639ba7101aa9c300022e8d6c9c3
def w0367 : Vec := zWeightH1 11 0x18fc002475918fd9022a48ec8024b1f000b211531f
def w0368 : Vec := zWeightH1 11 0x18fc0c2275a18fd9021644ec803db1f030b410b31f
def w0369 : Vec := zWeightH1 11 0x18fc0d22559d8fd9021244ac803db1f034b390931f
def w0370 : Vec := zWeightH1 13 0x4e1c05e73f42f4e1d3886c039fa7100b69c3017a178d809c3
def w0371 : Vec := zWeightH1 11 0x18fc07a515558fd902284a2c800bb1f01eaa91431f
def w0372 : Vec := zWeightH1 11 0x18fc0019f4e1455901c233ec8063b1f0009c0e131f
def w0373 : Vec := zWeightH1 14 0x30d30240a7f4a924df61a8c5429fd86a220586902412a43151869
def w0374 : Vec := zWeightH1 11 0x18fc141334cd26d90176266c80a3b1f050998bb31f
def w0375 : Vec := zWeightH1 11 0x18fc1f10f4d91fd9015821ec80bcb1f07c9b0ac31f
def w0376 : Vec := zWeightH1 13 0x4e1c2182df3d136ed3883ce16fa710a769c30861e8879c9c3
def w0377 : Vec := zWeightH1 11 0x18fc1b0ed4a50ed901481dac80c4b1f06c948a431f
def w0378 : Vec := zWeightH1 13 0x4e1c00031135032f538846e188a7108469a70001a808dc9a7
def w0379 : Vec := zWeightH1 14 0x30d3000053a2070923316083414e8c584edcfd5000081c20d0fd5
def w0380 : Vec := zWeightH1 11 0x18fc000be204424c710417c63949a0100040882201
def w0381 : Vec := zWeightH1 17 0x61a7c000034b61df50db44bfb83d321a5b17f714e367b2300000efa87a647b23
def w0382 : Vec := zWeightH1 11 0x18fc000ee1d42f4c10f21dc609609ef0003a8791ef
def w0383 : Vec := zWeightH1 11 0x18fc001061c0264be0ea20c5f16c9e5000380751e5
def w0384 : Vec := zWeightH1 11 0x18fc0011e1a81ccbb0e023c5d9779db000350701db
def w0385 : Vec := zWeightH1 14 0x30d3000096c18a025f2ce869a25b0b3a5e14e4b00006281a68e4b
def w0386 : Vec := zWeightH1 11 0x18fc0015217809cb50d02a45a9909c70002f0681c7
def w0387 : Vec := zWeightH1 13 0x4e1c00047a11000008ac26e23d115945656300008804dc563
def w0388 : Vec := zWeightH1 11 0x18fc0016e158000ad0c62dc5699f9b30002b0631b3
def w0389 : Vec := zWeightH1 11 0x18fc0017e144050a90c22fc549a99a9000288611a9
def w0390 : Vec := zWeightH1 13 0x4e1ccfc0f53854e213869c307aa70e70e9c433f1c293869c4
def w0391 : Vec := zWeightH1 13 0x4e1cd040d13784e213869c3068a70e70e9c43411bc13869c4
def w0392 : Vec := zWeightH1 11 0x18fd90026488cc98fb1f04cc7f1fb206409118fb20
def w0393 : Vec := zWeightH1 11 0x18fd90030478cd98fb1f060c7f1fb206408f18fb20
def w0394 : Vec := zWeightH1 14 0x30d361a90320a7c5610fcd86940c83f3c34d86a61a829f61a586a
def w0395 : Vec := zWeightH1 14 0x30d361a90620ad4501107d869418841fc34d86a61a82b561a586a
def w0396 : Vec := zWeightH1 13 0x4e1d38867a08588943269c333d064e70e9c44e2042d3869c4
def w0397 : Vec := zWeightH1 13 0x4e1d38868e08a87fc34a9c3347069670e9c44e204553869c4
def w0398 : Vec := zWeightH1 11 0x18fd9020e0a62e43db1f41c1ef1fb2064014d8fb20
def w0399 : Vec := zWeightH1 11 0x18fd902140aa2b440b1f4282071fb206401558fb20
def w0400 : Vec := zWeightH1 15 0x1869d86a201a0a422d743c3b0d340341e1f0d3b0d461a81485869b0d4
def w0401 : Vec := zWeightH1 15 0x1869d86a20780a9a2a8c3f0b0d340f01f870d3b0d461a81535869b0d4
def w0402 : Vec := zWeightH1 11 0x18fd902060a232c36b1f40c1b71fb206401458fb20
def w0403 : Vec := zWeightH1 11 0x18fd9020c0a62fc39b1f4181cf1fb2064014d8fb20
def w0404 : Vec := zWeightH1 16 0xc34f61a83e5409e11ae50b9961a73e540b99c34f61a861a809e161a761a8
def w0405 : Vec := zWeightH1 16 0xc34f61a83f040a3319830c4361a73f040c43c34f61a861a80a3361a761a8
def w0406 : Vec := zWeightH1 14 0x30d361a8f8a09e46d50b158693e282c5c34d86a61a827961a586a
def w0407 : Vec := zWeightH1 14 0x30d361a8fb60a3467d0bbd8693ed82efc34d86a61a828d61a586a
def w0408 : Vec := zWeightH1 15 0x1869d86a1efc09ea378c2a6b0d33df815370d3b0d461a813d5869b0d4
def w0409 : Vec := zWeightH1 15 0x1869d86a1f540a3a34d42d0b0d33ea816870d3b0d461a81475869b0d4
def w0410 : Vec := zWeightH1 15 0x1869d86a1ee809f6385c284b0d33dd014270d3b0d461a813ed869b0d4
def w0411 : Vec := zWeightH1 15 0x1869d86a1f3e0a4635ac2aeb0d33e7c15770d3b0d461a8148d869b0d4
def w0412 : Vec := zWeightH1 15 0x1869d86a1ecc09e238e426cb0d33d9813670d3b0d461a813c5869b0d4
def w0413 : Vec := zWeightH1 15 0x1869d86a1f200a2e3634295b0d33e4014af0d3b0d461a8145d869b0d4
def w0414 : Vec := zWeightH1 13 0x4e1d38860205d8a6c2569c330104ae70e9c44e202ed3869c4
def w0415 : Vec := zWeightH1 13 0x4e1d38861406189e427a9c330a04f670e9c44e2030d3869c4
def w0416 : Vec := zWeightH1 11 0x18fd901ec0763542fb1f3d817f1fb206400ed8fb20
def w0417 : Vec := zWeightH1 11 0x18fd901f207a32432b1f3e41971fb206400f58fb20
def w0418 : Vec := zWeightH1 11 0x18fd901f80c645409b1f3f004f1fb2064018d8fb20
def w0419 : Vec := zWeightH1 11 0x18fd901fe0ca42c0cb1f3fc0671fb206401958fb20
def w0420 : Vec := zWeightH1 13 0x4e1d3886120968d0407a9c330900f670e9c44e204b53869c4
def w0421 : Vec := zWeightH1 13 0x4e1d3886220998c8409a9c3311013670e9c44e204cd3869c4
def w0422 : Vec := zWeightH1 15 0x1869d86a1e5a0c0641b406fb0d33cb4037f0d3b0d461a8180d869b0d4
def w0423 : Vec := zWeightH1 15 0x1869d86a1eaa0c4e3f24097b0d33d5404bf0d3b0d461a8189d869b0d4
def w0424 : Vec := zWeightH1 11 0x18fd901f20c643c04b1f3e40271fb2064018d8fb20
def w0425 : Vec := zWeightH1 11 0x18fd901f60ca40c06b1f3ec0371fb206401958fb20
def w0426 : Vec := zWeightH1 11 0x18fd901f20ce44401b1f3e400f1fb2064019d8fb20
def w0427 : Vec := zWeightH1 11 0x18fd901f60d241c03b1f3ec01f1fb206401a58fb20
def w0428 : Vec := zWeightH1 13 0x4e1d3886120a48d740089c3309001270e9c44e205253869c4
def w0429 : Vec := zWeightH1 13 0x4e1d3886220a78cf40169c3311002e70e9c44e2053d3869c4
def w0430 : Vec := zWeightH1 11 0x18fd901f20d64540331f3e401b1fb206401ad8fb20
def w0431 : Vec := zWeightH1 11 0x18fd901f60da42c0131f3ec00b1fb206401b58fb20
def w0432 : Vec := zWeightH1 11 0x18fd901f20da45c0631f3e40331fb206401b58fb20
def w0433 : Vec := zWeightH1 11 0x18fd901f60de4340431f3ec0231fb206401bd8fb20
def w0434 : Vec := zWeightH1 15 0x1869d86a1e6e0dd244cc09430d33cdc04a30d3b0d461a81ba5869b0d4
def w0435 : Vec := zWeightH1 15 0x1869d86a1eba0e16424406c30d33d7403630d3b0d461a81c2d869b0d4
def w0436 : Vec := zWeightH1 13 0x4e1d3886180b58dd409c9c330c013a70e9c44e205ad3869c4
def w0437 : Vec := zWeightH1 13 0x4e1d3886280b88d5407c9c331400fa70e9c44e205c53869c4
def w0438 : Vec := zWeightH1 13 0x4e1d38861a0b98dec0c09c330d018270e9c44e205cd3869c4
def w0439 : Vec := zWeightH1 13 0x4e1d38862a0bc8d6c0a09c3315014270e9c44e205e53869c4
def w0440 : Vec := zWeightH1 14 0x30d361a8f480eec8c504818693d20120c34d86a61a83bb61a586a
def w0441 : Vec := zWeightH1 14 0x30d361a8f6e0f2c87303e18693db80f8c34d86a61a83cb61a586a
def w0442 : Vec := zWeightH1 14 0x30d361a8f4e0f548d305418693d38150c34d86a61a83d561a586a
def w0443 : Vec := zWeightH1 14 0x30d361a8f740f8c88304a18693dd0128c34d86a61a83e361a586a
def w0444 : Vec := zWeightH1 13 0x4e1d3886220c98e341349c3311026a70e9c44e2064d3869c4
def w0445 : Vec := zWeightH1 13 0x4e1d3886320cc8db41109c3319022270e9c44e206653869c4
def w0446 : Vec := zWeightH1 11 0x18fd901f810648c1c31f3f00e31fb2064020d8fb20
def w0447 : Vec := zWeightH1 11 0x18fd901fc10a4641931f3f80cb1fb206402158fb20
def w0448 : Vec := zWeightH1 15 0x1869d86a1ece10a247f41e030d33d9c0f030d3b0d461a82145869b0d4
def w0449 : Vec := zWeightH1 15 0x1869d86a1f1810da45741b730d33e300dbb0d3b0d461a821b5869b0d4
def w0450 : Vec := zWeightH1 11 0x18fd901fa11649c2231f3f41131fb2064022d8fb20
def w0451 : Vec := zWeightH1 11 0x18fd901fe11a4741f31f3fc0fb1fb206402358fb20
def w0452 : Vec := zWeightH1 11 0x18fd901fc11e4a42531f3f812b1fb2064023d8fb20
def w0453 : Vec := zWeightH1 11 0x18fd9020012247c2231f4001131fb206402458fb20
def w0454 : Vec := zWeightH1 11 0x18fd901fc1264ac2831f3f81431fb2064024d8fb20
def w0455 : Vec := zWeightH1 11 0x18fd9020212a4842631f4041331fb206402558fb20
def w0456 : Vec := zWeightH1 11 0x18fd901fe12e4b42b31f3fc15b1fb2064025d8fb20
def w0457 : Vec := zWeightH1 11 0x18fd9020413248c2931f40814b1fb206402658fb20
def w0458 : Vec := zWeightH1 13 0x4e1d3886400f48ed42489c3320049270e9c44e207a53869c4
def w0459 : Vec := zWeightH1 13 0x4e1d3886500f68e542289c3328045270e9c44e207b53869c4
def w0460 : Vec := zWeightH1 13 0x4e1d3886460fb8ee42749c332304ea70e9c44e207dd3869c4
def w0461 : Vec := zWeightH1 13 0x4e1d3886540fd8e642509c332a04a270e9c44e207ed3869c4
def w0462 : Vec := zWeightH1 11 0x18fd9020414a4cc3531f4081ab1fb206402958fb20
def w0463 : Vec := zWeightH1 11 0x18fd9020814e4a43331f41019b1fb2064029d8fb20
def w0464 : Vec := zWeightH1 13 0x4e1d3886541098f142c89c332a059270e9c44e2084d3869c4
def w0465 : Vec := zWeightH1 13 0x4e1d38866210b8e942a49c3331054a70e9c44e2085d3869c4
def w0466 : Vec := zWeightH1 11 0x18fd9020815a4d43c31f4101e31fb206402b58fb20
def w0467 : Vec := zWeightH1 11 0x18fd9020c15e4ac3931f4181cb1fb206402bd8fb20
def w0468 : Vec := zWeightH1 13 0x4e1d3886621188f3c31c9c3331063a70e9c44e208c53869c4
def w0469 : Vec := zWeightH1 13 0x4e1d38867011a8ebc2f89c333805f270e9c44e208d53869c4
def w0470 : Vec := zWeightH1 13 0x4e1d35867212f8ebc38c9c3339071a70e9c44d6097d3869c4
def w0471 : Vec := zWeightH1 13 0x4e1d36867c12b8e7434c9c333e069a70e9c44da095d3869c4
def w0472 : Vec := zWeightH1 13 0x4e1d30c68814d8df441c9c3344083a70e9c44c30a6d3869c4
def w0473 : Vec := zWeightH1 13 0x4e1d32069214a8dac3dc9c334907ba70e9c44c80a553869c4
def w0474 : Vec := zWeightH1 13 0x4e1d2e46981628d8c4809c334c090270e9c44b90b153869c4
def w0475 : Vec := zWeightH1 13 0x4e1d2f46a415f8d3c4449c3352088a70e9c44bd0afd3869c4
def w0476 : Vec := zWeightH1 16 0xc34f5d3642ca1de1204d191661a742ca1916c34f61a85d361de161a761a8
def w0477 : Vec := zWeightH1 16 0xc34f5d8a43361da51f8317ee61a7433617eec34f61a85d8a1da561a761a8
def w0478 : Vec := zWeightH1 13 0x4e1d2846be1908c9c5609c335f0ac270e9c44a10c853869c4
def w0479 : Vec := zWeightH1 13 0x4e1d2946ca18e8c445289c33650a5270e9c44a50c753869c4
def w0480 : Vec := zWeightH1 11 0x18fd7922e2163ec7531f45c3ab1fb205e442d8fb20
def w0481 : Vec := zWeightH1 11 0x18fd7a2322123d47131f46438b1fb205e84258fb20
def w0482 : Vec := zWeightH1 14 0x30d35b0913622a476d1ee986944d87bac34d86a5b088a961a586a
def w0483 : Vec := zWeightH1 14 0x30d35b51152226c7351dc98694548772c34d86a5b5089b61a586a
def w0484 : Vec := zWeightH1 14 0x30d35a9916023ec75120818694580820c34d86a5a988fb61a586a
def w0485 : Vec := zWeightH1 14 0x30d35ad917c23bc7171f6186945f07d8c34d86a5ad88ef61a586a
def w0486 : Vec := zWeightH1 11 0x18fd6924628a3449931f48c4cb1fb205a45158fb20
def w0487 : Vec := zWeightH1 11 0x18fd6924a28a3249431f4944a31fb205a45158fb20
def w0488 : Vec := zWeightH1 11 0x18fd6924a2963549c31f4944e31fb205a452d8fb20
def w0489 : Vec := zWeightH1 11 0x18fd6a24e2923349731f49c4bb1fb205a85258fb20
def w0490 : Vec := zWeightH1 11 0x18fd672823323ccc331f50461b1fb2059c6658fb20
def w0491 : Vec := zWeightH1 11 0x18fd6828632e3a4bf31f50c5fb1fb205a065d8fb20
def w0492 : Vec := zWeightH1 13 0x4e1d16c7ec28f8bcc9c09c33f6138270e9c445b147d3869c4
def w0493 : Vec := zWeightH1 13 0x4e1d1787f828c8b4c9889c33fc131270e9c445e14653869c4
def w0494 : Vec := zWeightH1 11 0x18fd6229035a3b4cc31f5206631fb205886b58fb20
def w0495 : Vec := zWeightH1 11 0x18fd6329235638cc731f52463b1fb2058c6ad8fb20
def w0496 : Vec := zWeightH1 15 0x1869d5992b063542508cc9d30d3560c64eb0d3b0d456646a85869b0d4
def w0497 : Vec := zWeightH1 15 0x1869d59b2b42353e4d94c6130d35684630b0d3b0d4566c6a7d869b0d4
def w0498 : Vec := zWeightH1 13 0x4e1d1508942ab8f9ca1c9c344a143a70e9c4454155d3869c4
def w0499 : Vec := zWeightH1 13 0x4e1d1548a02ab8f049ec9c345013da70e9c4455155d3869c4
def w0500 : Vec := zWeightH1 14 0x30d356b9560359c97132b18695580cacc34d86a56b8d6761a586a
def w0501 : Vec := zWeightH1 14 0x30d356c157e359c91131c186955f8c70c34d86a56c0d6761a586a
def w0502 : Vec := zWeightH1 11 0x18fd662ba3664b4cf31f57467b1fb205986cd8fb20
def w0503 : Vec := zWeightH1 11 0x18fd662be366484cb31f57c65b1fb205986cd8fb20
def w0504 : Vec := zWeightH1 13 0x4e1d17c87a2ac8e1ca1c9c343d143a70e9c445f15653869c4
def w0505 : Vec := zWeightH1 13 0x4e1d17c8882ac8d7c9ec9c344413da70e9c445f15653869c4
def w0506 : Vec := zWeightH1 13 0x4e1d17c8722af8d74a209c3439144270e9c445f157d3869c4
def w0507 : Vec := zWeightH1 13 0x4e1d17c87e2af8cd49f09c343f13e270e9c445f157d3869c4
def w0508 : Vec := zWeightH1 13 0x4e1d18086a2b28cbca289c3435145270e9c446015953869c4
def w0509 : Vec := zWeightH1 13 0x4e1d1808762b18c1c9f49c343b13ea70e9c4460158d3869c4
def w0510 : Vec := zWeightH1 13 0x4e1d1988702ad8cbca189c3438143270e9c4466156d3869c4
def w0511 : Vec := zWeightH1 13 0x4e1d19887c2ad8c1c9e89c343e13d270e9c4466156d3869c4
def w0512 : Vec := zWeightH1 14 0x30d357f153e35cc7f3329186954f8ca4c34d86a57f0d7361a586a
def w0513 : Vec := zWeightH1 14 0x30d357f155e35cc78d31998695578c66c34d86a57f0d7361a586a
def w0514 : Vec := zWeightH1 13 0x4e1d19088e2b38ca4a209c3447144270e9c4464159d3869c4
def w0515 : Vec := zWeightH1 13 0x4e1d19489c2b38bfc9f09c344e13e270e9c4465159d3869c4
def w0516 : Vec := zWeightH1 13 0x4e1d18c89e2b68c8ca249c344f144a70e9c446315b53869c4
def w0517 : Vec := zWeightH1 13 0x4e1d18c8aa2b68be49f49c345513ea70e9c446315b53869c4
def w0518 : Vec := zWeightH1 11 0x18fd692c637240cce31f58c6731fb205a46e58fb20
def w0519 : Vec := zWeightH1 11 0x18fd692ca3723d4ca31f5946531fb205a46e58fb20
def w0520 : Vec := zWeightH1 14 0x30d358115d2360c7d332698695748c9ac34d86a5810d8361a586a
def w0521 : Vec := zWeightH1 14 0x30d358095f2360c767317186957c8c5cc34d86a5808d8361a586a
def w0522 : Vec := zWeightH1 14 0x30d357e15fa36447bb327186957e8c9cc34d86a57e0d9161a586a
def w0523 : Vec := zWeightH1 14 0x30d357e161a364474d31718695868c5cc34d86a57e0d9161a586a
def w0524 : Vec := zWeightH1 13 0x4e1d18c8da2b88c2ca149c346d142a70e9c446315c53869c4
def w0525 : Vec := zWeightH1 13 0x4e1d18c8e62b88b7c9e49c347313ca70e9c446315c53869c4
def w0526 : Vec := zWeightH1 11 0x18fd692da3723dccd31f5b466b1fb205a46e58fb20
def w0527 : Vec := zWeightH1 11 0x18fd692de3723a4c931f5bc64b1fb205a46e58fb20
def w0528 : Vec := zWeightH1 11 0x18fd682de3763cccd31f5bc66b1fb205a06ed8fb20
def w0529 : Vec := zWeightH1 11 0x18fd682e2376394c931f5c464b1fb205a06ed8fb20
def w0530 : Vec := zWeightH1 15 0x1869d5e72d2036463a14c7b30d35a4063db0d3b0d4579c6c8d869b0d4
def w0531 : Vec := zWeightH1 15 0x1869d5e62d62364a3684c3b30d35ac461db0d3b0d457986c95869b0d4
def w0532 : Vec := zWeightH1 14 0x30d357e96b235c472d31818695ac8c60c34d86a57e8d7161a586a
def w0533 : Vec := zWeightH1 14 0x30d357e96d235cc6b930818695b48c20c34d86a57e8d7361a586a
def w0534 : Vec := zWeightH1 11 0x18fd672ec37238cca31f5d86531fb2059c6e58fb20
def w0535 : Vec := zWeightH1 11 0x18fd672f0372354c631f5e06331fb2059c6e58fb20
def w0536 : Vec := zWeightH1 11 0x18fd662f2372374ca31f5e46531fb205986e58fb20
def w0537 : Vec := zWeightH1 11 0x18fd662f6372334c631f5ec6331fb205986e58fb20
def w0538 : Vec := zWeightH1 11 0x18fd672f636a35cc831f5ec6431fb2059c6d58fb20
def w0539 : Vec := zWeightH1 11 0x18fd672fa36a324c431f5f46231fb2059c6d58fb20
def w0540 : Vec := zWeightH1 11 0x18fd662fa36a33cc731f5f463b1fb205986d58fb20
def w0541 : Vec := zWeightH1 11 0x18fd662fe36a2fcc331f5fc61b1fb205986d58fb20
def w0542 : Vec := zWeightH1 14 0x30d3570176c359461330818695db0c20c34d86a5700d6561a586a
def w0543 : Vec := zWeightH1 14 0x30d356f978e359c59b2f798695e38bdec34d86a56f8d6761a586a
def w0544 : Vec := zWeightH1 13 0x4e1d17096c2a6896499c9c34b6133a70e9c445c15353869c4
def w0545 : Vec := zWeightH1 13 0x4e1d17097a2a788a49689c34bd12d270e9c445c153d3869c4
def w0546 : Vec := zWeightH1 13 0x4e1d16097a2a788ec9909c34bd132270e9c4458153d3869c4
def w0547 : Vec := zWeightH1 13 0x4e1d1609882a7882c95c9c34c412ba70e9c4458153d3869c4
def w0548 : Vec := zWeightH1 14 0x30d357117d4349455b2f718695f50bdcc34d86a5710d2561a586a
def w0549 : Vec := zWeightH1 14 0x30d357097f834a44df2e698695fe0b9ac34d86a5708d2961a586a
def w0550 : Vec := zWeightH1 13 0x4e1d1589962a0880c9709c34cb12e270e9c445615053869c4
def w0551 : Vec := zWeightH1 13 0x4e1d1589a62a1874493c9c34d3127a70e9c4456150d3869c4
def w0552 : Vec := zWeightH1 11 0x18fd6331235a294c131f62460b1fb2058c6b58fb20
def w0553 : Vec := zWeightH1 11 0x18fd6331635e254bd31f62c5eb1fb2058c6bd8fb20
def w0554 : Vec := zWeightH1 11 0x18fd8c31f0278fd9031f63ec831fb2063004d8fb20
def w0555 : Vec := zWeightH1 11 0x18fd9031f0918fd9031f63ec831fb206401218fb20
def w0556 : Vec := zWeightH1 11 0x18fd8031f30a21d73b1f63eb9f203206006158fb20
def oldgap0 : Rows := ⟨0xffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffff⟩
def livegap0 : Rows := ⟨0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩
def q000 : Cell := ⟨false,true,true,63,32,8,w0000,w0001⟩
def q001 : Cell := ⟨false,true,true,64,100,9,w0002,w0003⟩
def q002 : Cell := ⟨false,true,true,65,100,9,w0004,w0005⟩
def q003 : Cell := ⟨false,true,true,66,32,9,w0006,w0007⟩
def q004 : Cell := ⟨false,true,true,67,32,9,w0008,w0009⟩
def q005 : Cell := ⟨false,true,true,68,32,9,w0010,w0011⟩
def q006 : Cell := ⟨false,true,true,69,100,9,w0012,w0013⟩
def q007 : Cell := ⟨false,true,true,70,100,9,w0014,w0015⟩
def q008 : Cell := ⟨false,true,true,71,250,9,w0016,w0017⟩
def q009 : Cell := ⟨false,true,true,72,32,8,w0018,w0019⟩
def q010 : Cell := ⟨false,true,true,73,100,8,w0020,w0021⟩
def q011 : Cell := ⟨false,true,true,74,100,8,w0022,w0023⟩
def q012 : Cell := ⟨false,true,true,75,32,7,w0024,w0025⟩
def q013 : Cell := ⟨false,true,true,76,100,7,w0026,w0027⟩
def q014 : Cell := ⟨false,true,true,77,32,7,w0028,w0029⟩
def q015 : Cell := ⟨false,true,true,78,250,7,w0030,w0031⟩
def q016 : Cell := ⟨false,true,true,79,100,7,w0032,w0033⟩
def q017 : Cell := ⟨false,true,true,80,32,6,w0034,w0035⟩
def q018 : Cell := ⟨false,true,true,81,32,6,w0036,w0037⟩
def q019 : Cell := ⟨false,true,true,82,32,6,w0038,w0039⟩
def q020 : Cell := ⟨false,true,true,83,100,6,w0040,w0041⟩
def q021 : Cell := ⟨false,true,true,84,32,6,w0042,w0043⟩
def q022 : Cell := ⟨false,true,true,85,32,6,w0044,w0045⟩
def q023 : Cell := ⟨false,true,true,86,100,6,w0046,w0047⟩
def q024 : Cell := ⟨false,true,true,87,32,6,w0048,w0049⟩
def q025 : Cell := ⟨false,true,true,88,100,6,w0050,w0051⟩
def q026 : Cell := ⟨false,true,true,89,100,6,w0052,w0053⟩
def q027 : Cell := ⟨false,true,true,90,100,6,w0054,w0055⟩
def q028 : Cell := ⟨false,true,true,91,32,6,w0056,w0057⟩
def q029 : Cell := ⟨false,true,true,92,100,6,w0058,w0059⟩
def q030 : Cell := ⟨false,true,true,93,32,6,w0060,w0061⟩
def q031 : Cell := ⟨false,true,true,94,100,6,w0062,w0063⟩
def g00 : List Cell := [q000,q001,q002,q003,q004,q005,q006,q007,q008,q009,q010,q011,q012,q013,q014,q015,q016,q017,q018,q019,q020,q021,q022,q023,q024,q025,q026,q027,q028,q029,q030,q031]
def q032 : Cell := ⟨false,true,true,95,250,6,w0064,w0065⟩
def q033 : Cell := ⟨false,true,true,96,100,6,w0066,w0067⟩
def q034 : Cell := ⟨false,true,true,97,250,6,w0068,w0069⟩
def q035 : Cell := ⟨false,true,true,98,1000,6,w0070,w0071⟩
def q036 : Cell := ⟨false,true,true,99,32,5,w0072,w0073⟩
def q037 : Cell := ⟨false,true,true,100,32,5,w0074,w0075⟩
def q038 : Cell := ⟨false,true,true,101,32,5,w0076,w0077⟩
def q039 : Cell := ⟨false,true,true,102,32,5,w0078,w0079⟩
def q040 : Cell := ⟨false,true,true,103,100,5,w0080,w0081⟩
def q041 : Cell := ⟨false,true,true,104,100,5,w0082,w0083⟩
def q042 : Cell := ⟨false,true,true,105,100,5,w0084,w0085⟩
def q043 : Cell := ⟨false,true,true,106,32,4,w0086,w0087⟩
def q044 : Cell := ⟨false,true,true,107,32,4,w0088,w0089⟩
def q045 : Cell := ⟨false,true,true,108,32,4,w0090,w0091⟩
def q046 : Cell := ⟨false,true,true,109,100,4,w0092,w0093⟩
def q047 : Cell := ⟨false,true,true,110,100,4,w0094,w0095⟩
def q048 : Cell := ⟨false,true,true,111,32,3,w0096,w0097⟩
def q049 : Cell := ⟨false,true,true,112,32,3,w0096,w0097⟩
def q050 : Cell := ⟨false,true,true,113,100,3,w0098,w0099⟩
def q051 : Cell := ⟨false,true,true,114,100,3,w0100,w0101⟩
def q052 : Cell := ⟨false,true,true,115,100,3,w0102,w0103⟩
def q053 : Cell := ⟨false,true,true,116,100,3,w0104,w0105⟩
def q054 : Cell := ⟨false,true,true,117,250,3,w0106,w0107⟩
def q055 : Cell := ⟨false,true,true,118,32,2,w0108,w0109⟩
def q056 : Cell := ⟨false,true,true,119,32,2,w0108,w0109⟩
def q057 : Cell := ⟨false,true,true,120,32,2,w0110,w0111⟩
def q058 : Cell := ⟨false,true,true,121,100,2,w0112,w0113⟩
def q059 : Cell := ⟨false,true,true,122,100,2,w0114,w0115⟩
def q060 : Cell := ⟨false,true,true,123,100,2,w0114,w0115⟩
def q061 : Cell := ⟨false,true,true,124,32,2,w0116,w0117⟩
def q062 : Cell := ⟨false,true,true,125,32,2,w0116,w0117⟩
def q063 : Cell := ⟨false,true,true,126,32,2,w0116,w0117⟩
def g01 : List Cell := [q032,q033,q034,q035,q036,q037,q038,q039,q040,q041,q042,q043,q044,q045,q046,q047,q048,q049,q050,q051,q052,q053,q054,q055,q056,q057,q058,q059,q060,q061,q062,q063]
def q064 : Cell := ⟨false,true,true,127,500,3,w0118,w0119⟩
def q065 : Cell := ⟨false,true,true,128,32,3,w0120,w0121⟩
def q066 : Cell := ⟨false,true,true,129,32,3,w0120,w0121⟩
def q067 : Cell := ⟨false,true,true,130,100,3,w0122,w0123⟩
def q068 : Cell := ⟨false,true,true,131,100,4,w0124,w0125⟩
def q069 : Cell := ⟨false,true,true,132,100,4,w0124,w0125⟩
def q070 : Cell := ⟨false,true,true,133,100,4,w0126,w0127⟩
def q071 : Cell := ⟨false,true,true,134,100,4,w0126,w0127⟩
def q072 : Cell := ⟨false,true,true,135,100,4,w0126,w0127⟩
def q073 : Cell := ⟨false,true,true,136,100,4,w0126,w0127⟩
def q074 : Cell := ⟨false,true,true,137,100,4,w0126,w0127⟩
def q075 : Cell := ⟨false,true,true,138,100,4,w0126,w0127⟩
def q076 : Cell := ⟨false,true,true,139,100,4,w0126,w0127⟩
def q077 : Cell := ⟨false,true,true,140,100,4,w0126,w0127⟩
def q078 : Cell := ⟨false,true,true,141,100,4,w0126,w0127⟩
def q079 : Cell := ⟨false,true,true,142,100,4,w0126,w0127⟩
def q080 : Cell := ⟨false,true,true,143,100,4,w0126,w0127⟩
def q081 : Cell := ⟨true,true,true,63,100,1,w0128,w0129⟩
def q082 : Cell := ⟨true,true,true,64,32,1,w0130,w0131⟩
def q083 : Cell := ⟨true,true,true,65,32,1,w0132,w0133⟩
def q084 : Cell := ⟨true,true,true,66,32,1,w0132,w0133⟩
def q085 : Cell := ⟨true,true,true,67,5000,3,w0134,w0135⟩
def q086 : Cell := ⟨true,true,true,68,32,3,w0136,w0137⟩
def q087 : Cell := ⟨true,true,true,69,32,3,w0136,w0137⟩
def q088 : Cell := ⟨true,true,true,70,32,3,w0136,w0137⟩
def q089 : Cell := ⟨true,true,true,71,32,5,w0138,w0139⟩
def q090 : Cell := ⟨true,true,true,72,32,5,w0138,w0139⟩
def q091 : Cell := ⟨true,true,true,73,32,6,w0140,w0141⟩
def q092 : Cell := ⟨true,true,true,74,32,6,w0140,w0141⟩
def q093 : Cell := ⟨true,true,true,75,32,7,w0142,w0143⟩
def q094 : Cell := ⟨true,true,true,76,32,7,w0142,w0143⟩
def q095 : Cell := ⟨true,true,true,77,32,8,w0144,w0145⟩
def g02 : List Cell := [q064,q065,q066,q067,q068,q069,q070,q071,q072,q073,q074,q075,q076,q077,q078,q079,q080,q081,q082,q083,q084,q085,q086,q087,q088,q089,q090,q091,q092,q093,q094,q095]
def q096 : Cell := ⟨true,true,true,78,100,8,w0146,w0147⟩
def q097 : Cell := ⟨true,true,true,79,100,9,w0148,w0149⟩
def q098 : Cell := ⟨true,true,true,80,32,9,w0150,w0151⟩
def q099 : Cell := ⟨true,true,true,81,100,9,w0152,w0153⟩
def q100 : Cell := ⟨true,true,true,82,100,10,w0154,w0155⟩
def q101 : Cell := ⟨true,true,true,83,32,10,w0156,w0157⟩
def q102 : Cell := ⟨true,true,true,84,32,10,w0158,w0159⟩
def q103 : Cell := ⟨true,true,true,85,32,10,w0158,w0159⟩
def q104 : Cell := ⟨true,true,true,86,32,11,w0160,w0161⟩
def q105 : Cell := ⟨true,true,true,87,100,11,w0162,w0163⟩
def q106 : Cell := ⟨true,true,true,88,32,11,w0164,w0165⟩
def q107 : Cell := ⟨true,true,true,89,500,12,w0166,w0167⟩
def q108 : Cell := ⟨true,true,true,90,100,12,w0168,w0169⟩
def q109 : Cell := ⟨true,true,true,91,100,12,w0170,w0171⟩
def q110 : Cell := ⟨true,true,true,92,32,12,w0172,w0173⟩
def q111 : Cell := ⟨true,true,true,93,32,12,w0172,w0173⟩
def q112 : Cell := ⟨true,true,true,94,32,12,w0174,w0175⟩
def q113 : Cell := ⟨true,true,true,95,32,12,w0174,w0175⟩
def q114 : Cell := ⟨true,true,true,96,32,12,w0176,w0177⟩
def q115 : Cell := ⟨true,true,true,97,32,12,w0178,w0179⟩
def q116 : Cell := ⟨true,true,true,98,32,12,w0180,w0181⟩
def q117 : Cell := ⟨true,true,true,99,32,12,w0182,w0183⟩
def q118 : Cell := ⟨true,true,true,100,32,12,w0184,w0185⟩
def q119 : Cell := ⟨true,true,true,101,250,12,w0186,w0187⟩
def q120 : Cell := ⟨true,true,true,102,32,11,w0188,w0189⟩
def q121 : Cell := ⟨true,true,true,103,100,11,w0190,w0191⟩
def q122 : Cell := ⟨true,true,true,104,100,11,w0192,w0193⟩
def q123 : Cell := ⟨true,true,true,105,32,10,w0194,w0195⟩
def q124 : Cell := ⟨true,true,true,106,32,10,w0196,w0197⟩
def q125 : Cell := ⟨true,true,true,107,100,10,w0198,w0199⟩
def q126 : Cell := ⟨true,true,true,108,32,9,w0200,w0201⟩
def q127 : Cell := ⟨true,true,true,109,32,9,w0202,w0203⟩
def g03 : List Cell := [q096,q097,q098,q099,q100,q101,q102,q103,q104,q105,q106,q107,q108,q109,q110,q111,q112,q113,q114,q115,q116,q117,q118,q119,q120,q121,q122,q123,q124,q125,q126,q127]
def q128 : Cell := ⟨true,true,true,110,32,8,w0204,w0205⟩
def q129 : Cell := ⟨true,true,true,111,32,8,w0206,w0207⟩
def q130 : Cell := ⟨true,true,true,112,100,8,w0208,w0209⟩
def q131 : Cell := ⟨true,true,true,113,100,7,w0210,w0211⟩
def q132 : Cell := ⟨true,true,true,114,32,7,w0212,w0213⟩
def q133 : Cell := ⟨true,true,true,115,250,7,w0214,w0215⟩
def q134 : Cell := ⟨true,true,true,116,32,6,w0216,w0217⟩
def q135 : Cell := ⟨true,true,true,117,100,6,w0218,w0219⟩
def q136 : Cell := ⟨true,true,true,118,100,6,w0220,w0221⟩
def q137 : Cell := ⟨true,true,true,119,32,5,w0222,w0223⟩
def q138 : Cell := ⟨true,true,true,120,32,5,w0222,w0223⟩
def q139 : Cell := ⟨true,true,true,121,100,5,w0224,w0225⟩
def q140 : Cell := ⟨true,true,true,122,32,5,w0226,w0227⟩
def q141 : Cell := ⟨true,true,true,123,500,5,w0228,w0229⟩
def q142 : Cell := ⟨true,true,true,124,32,4,w0230,w0231⟩
def q143 : Cell := ⟨true,true,true,125,100,4,w0232,w0233⟩
def q144 : Cell := ⟨true,true,true,126,32,4,w0234,w0235⟩
def q145 : Cell := ⟨true,true,true,127,100,4,w0236,w0237⟩
def q146 : Cell := ⟨true,true,true,128,100,4,w0238,w0239⟩
def q147 : Cell := ⟨true,true,true,129,250,4,w0240,w0241⟩
def q148 : Cell := ⟨true,true,true,130,250,4,w0242,w0243⟩
def q149 : Cell := ⟨true,true,true,131,32,3,w0244,w0245⟩
def q150 : Cell := ⟨true,true,true,132,32,3,w0244,w0245⟩
def q151 : Cell := ⟨true,true,true,133,32,3,w0244,w0245⟩
def q152 : Cell := ⟨true,true,true,134,32,3,w0246,w0247⟩
def q153 : Cell := ⟨true,true,true,135,32,3,w0246,w0247⟩
def q154 : Cell := ⟨true,true,true,136,32,3,w0246,w0247⟩
def q155 : Cell := ⟨true,true,true,137,100,3,w0248,w0249⟩
def q156 : Cell := ⟨true,true,true,138,100,3,w0248,w0249⟩
def q157 : Cell := ⟨true,true,true,139,32,3,w0250,w0251⟩
def q158 : Cell := ⟨true,true,true,140,32,3,w0250,w0251⟩
def q159 : Cell := ⟨true,true,true,141,32,3,w0250,w0251⟩
def g04 : List Cell := [q128,q129,q130,q131,q132,q133,q134,q135,q136,q137,q138,q139,q140,q141,q142,q143,q144,q145,q146,q147,q148,q149,q150,q151,q152,q153,q154,q155,q156,q157,q158,q159]
def q160 : Cell := ⟨true,true,true,142,32,3,w0250,w0251⟩
def q161 : Cell := ⟨true,true,true,143,32,3,w0250,w0251⟩
def g05 : List Cell := [q160,q161]
def stagegap0 : Stage := ⟨oldgap0,livegap0,g00 ++ g01 ++ g02 ++ g03 ++ g04 ++ g05⟩
def endgap0 : Rows := ⟨0xffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffff,0x7fffffffffffffff,0xffffffffffffffffffffffffffffffffffff,0x7fffffffffffffff⟩
def oldreg0 : Rows := ⟨0xffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffff,0x0,0x0,0x0,0x0⟩
def livereg0 : Rows := ⟨0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x0,0x0,0x0,0x0⟩
def q162 : Cell := ⟨false,false,true,0,250,1,w0252,w0253⟩
def q163 : Cell := ⟨false,false,true,1,250,1,w0252,w0253⟩
def q164 : Cell := ⟨false,false,true,2,250,1,w0252,w0253⟩
def q165 : Cell := ⟨false,false,true,3,250,1,w0252,w0253⟩
def q166 : Cell := ⟨false,false,true,4,100,1,w0254,w0255⟩
def q167 : Cell := ⟨false,false,true,5,100,1,w0254,w0255⟩
def q168 : Cell := ⟨false,false,true,6,100,1,w0254,w0255⟩
def q169 : Cell := ⟨false,false,true,7,250,1,w0256,w0257⟩
def q170 : Cell := ⟨false,false,true,8,250,1,w0256,w0257⟩
def q171 : Cell := ⟨false,false,true,9,500,1,w0258,w0259⟩
def q172 : Cell := ⟨false,false,true,10,500,1,w0258,w0259⟩
def q173 : Cell := ⟨false,false,true,11,500,1,w0260,w0261⟩
def q174 : Cell := ⟨false,false,true,12,2000,1,w0262,w0263⟩
def q175 : Cell := ⟨false,false,true,68,1000,0,w0264,w0265⟩
def q176 : Cell := ⟨false,false,true,69,250,0,w0266,w0267⟩
def q177 : Cell := ⟨false,false,true,70,250,0,w0266,w0267⟩
def q178 : Cell := ⟨false,false,true,71,32,0,w0268,w0269⟩
def q179 : Cell := ⟨false,false,true,72,32,0,w0268,w0269⟩
def q180 : Cell := ⟨false,false,true,73,100,0,w0270,w0271⟩
def q181 : Cell := ⟨false,false,true,74,100,0,w0270,w0271⟩
def q182 : Cell := ⟨false,false,true,75,250,0,w0272,w0273⟩
def q183 : Cell := ⟨false,false,true,76,250,0,w0274,w0275⟩
def q184 : Cell := ⟨false,false,true,77,250,0,w0274,w0275⟩
def q185 : Cell := ⟨false,false,true,78,32,1,w0276,w0276⟩
def q186 : Cell := ⟨false,false,true,79,32,0,w0277,w0277⟩
def g06 : List Cell := [q162,q163,q164,q165,q166,q167,q168,q169,q170,q171,q172,q173,q174,q175,q176,q177,q178,q179,q180,q181,q182,q183,q184,q185,q186]
def stagereg0 : Stage := ⟨oldreg0,livereg0,g06⟩
def endreg0 : Rows := ⟨0xffffffffffffffffffffffffffffffffffff,0xffffffffffffffff000fffffffffffffe000,0x0,0x0,0x0,0x0⟩
def oldreg1 : Rows := ⟨0xffffffffffffffffffffffffffffffffffff,0xffffffffffffffff000fffffffffffffe000,0x0,0x0,0x0,0x0⟩
def livereg1 : Rows := ⟨0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffff001ffffffffffffffffffffffffffffffff001fffffffffffffe000,0x0,0x0,0x0,0x0⟩
def q187 : Cell := ⟨false,false,true,13,250,1,w0278,w0279⟩
def q188 : Cell := ⟨false,false,true,14,250,1,w0278,w0279⟩
def q189 : Cell := ⟨false,false,true,15,250,1,w0278,w0279⟩
def q190 : Cell := ⟨false,false,true,16,250,1,w0278,w0279⟩
def q191 : Cell := ⟨false,false,true,17,250,1,w0280,w0281⟩
def q192 : Cell := ⟨false,false,true,18,500,1,w0282,w0283⟩
def q193 : Cell := ⟨false,false,true,19,500,1,w0282,w0283⟩
def q194 : Cell := ⟨false,false,true,20,100,1,w0284,w0285⟩
def q195 : Cell := ⟨false,false,true,21,250,1,w0286,w0287⟩
def q196 : Cell := ⟨false,false,true,22,500,1,w0288,w0289⟩
def q197 : Cell := ⟨false,false,true,23,250,1,w0290,w0291⟩
def q198 : Cell := ⟨false,false,true,24,500,1,w0292,w0293⟩
def q199 : Cell := ⟨false,false,true,25,500,1,w0294,w0295⟩
def q200 : Cell := ⟨false,false,true,26,500,1,w0294,w0295⟩
def q201 : Cell := ⟨false,false,true,27,1000,1,w0296,w0297⟩
def q202 : Cell := ⟨false,false,true,28,500,1,w0298,w0299⟩
def q203 : Cell := ⟨false,false,true,29,500,1,w0298,w0299⟩
def q204 : Cell := ⟨false,false,true,30,250,1,w0300,w0301⟩
def q205 : Cell := ⟨false,false,true,31,250,1,w0300,w0301⟩
def q206 : Cell := ⟨false,false,true,32,500,1,w0302,w0303⟩
def q207 : Cell := ⟨false,false,true,33,2000,1,w0304,w0305⟩
def q208 : Cell := ⟨false,false,true,34,500,1,w0306,w0307⟩
def q209 : Cell := ⟨false,false,true,35,1000,1,w0308,w0309⟩
def q210 : Cell := ⟨false,false,true,36,1000,1,w0310,w0311⟩
def q211 : Cell := ⟨false,false,true,37,5000,1,w0312,w0313⟩
def q212 : Cell := ⟨false,false,true,56,100,1,w0314,w0315⟩
def q213 : Cell := ⟨false,false,true,57,500,1,w0316,w0317⟩
def q214 : Cell := ⟨false,false,true,58,2000,1,w0318,w0319⟩
def g07 : List Cell := [q187,q188,q189,q190,q191,q192,q193,q194,q195,q196,q197,q198,q199,q200,q201,q202,q203,q204,q205,q206,q207,q208,q209,q210,q211,q212,q213,q214]
def stagereg1 : Stage := ⟨oldreg1,livereg1,g07⟩
def endreg1 : Rows := ⟨0xffffffffffffffffffffffffffffffffffff,0xffffffffffffffff000ff8ffffc000000000,0x0,0x0,0x0,0x0⟩
def oldreg2 : Rows := ⟨0xffffffffffffffffffffffffffffffffffff,0xffffffffffffffff000ff8ffffc000000000,0x0,0x0,0x0,0x0⟩
def livereg2 : Rows := ⟨0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x7ffff3ff001ffffffffffffffffffffffffffffffff001ff9ffffc000000000,0x0,0x0,0x0,0x0⟩
def q215 : Cell := ⟨false,false,false,63,5000,2,w0320,w0321⟩
def q216 : Cell := ⟨false,false,false,64,1000,2,w0322,w0323⟩
def q217 : Cell := ⟨false,false,false,65,1000,2,w0322,w0323⟩
def q218 : Cell := ⟨false,false,false,66,500,2,w0324,w0325⟩
def q219 : Cell := ⟨false,false,false,67,500,2,w0324,w0325⟩
def q220 : Cell := ⟨false,false,false,68,1000,2,w0326,w0327⟩
def q221 : Cell := ⟨false,false,false,69,500,2,w0328,w0329⟩
def q222 : Cell := ⟨false,false,false,70,1000,2,w0330,w0331⟩
def q223 : Cell := ⟨false,false,false,71,500,2,w0332,w0333⟩
def q224 : Cell := ⟨false,false,false,72,500,2,w0332,w0333⟩
def q225 : Cell := ⟨false,false,false,73,1000,2,w0334,w0335⟩
def q226 : Cell := ⟨false,false,false,74,1000,2,w0336,w0337⟩
def q227 : Cell := ⟨false,false,false,112,10000,3,w0338,w0339⟩
def q228 : Cell := ⟨false,false,false,113,500,3,w0340,w0341⟩
def q229 : Cell := ⟨false,false,false,114,500,3,w0340,w0341⟩
def q230 : Cell := ⟨false,false,false,115,2000,3,w0342,w0343⟩
def q231 : Cell := ⟨false,false,false,116,1000,3,w0344,w0345⟩
def q232 : Cell := ⟨false,false,false,117,500,3,w0346,w0347⟩
def q233 : Cell := ⟨false,false,false,118,10000,3,w0348,w0349⟩
def q234 : Cell := ⟨false,false,false,119,5000,3,w0350,w0351⟩
def q235 : Cell := ⟨false,false,true,38,32,74,w0352,w0352⟩
def q236 : Cell := ⟨false,false,true,39,32,72,w0353,w0353⟩
def q237 : Cell := ⟨false,false,true,40,100,70,w0354,w0354⟩
def q238 : Cell := ⟨false,false,true,41,100,68,w0355,w0355⟩
def q239 : Cell := ⟨false,false,true,42,32,65,w0356,w0356⟩
def q240 : Cell := ⟨false,false,true,43,32,63,w0357,w0357⟩
def q241 : Cell := ⟨false,false,true,44,32,61,w0358,w0358⟩
def q242 : Cell := ⟨false,false,true,45,32,59,w0359,w0359⟩
def q243 : Cell := ⟨false,false,true,46,32,57,w0360,w0360⟩
def q244 : Cell := ⟨false,false,true,47,100,55,w0361,w0361⟩
def q245 : Cell := ⟨false,false,true,48,32,53,w0362,w0362⟩
def q246 : Cell := ⟨false,false,true,49,32,51,w0363,w0363⟩
def g08 : List Cell := [q215,q216,q217,q218,q219,q220,q221,q222,q223,q224,q225,q226,q227,q228,q229,q230,q231,q232,q233,q234,q235,q236,q237,q238,q239,q240,q241,q242,q243,q244,q245,q246]
def q247 : Cell := ⟨false,false,true,50,2000,50,w0364,w0364⟩
def q248 : Cell := ⟨false,false,true,51,100,48,w0365,w0365⟩
def q249 : Cell := ⟨false,false,true,52,100,46,w0366,w0366⟩
def q250 : Cell := ⟨false,false,true,53,32,44,w0367,w0367⟩
def q251 : Cell := ⟨false,false,true,54,32,42,w0368,w0368⟩
def q252 : Cell := ⟨false,false,true,55,32,40,w0369,w0369⟩
def q253 : Cell := ⟨false,false,true,59,100,33,w0370,w0370⟩
def q254 : Cell := ⟨false,false,true,60,32,31,w0371,w0371⟩
def q255 : Cell := ⟨false,false,true,61,32,29,w0372,w0372⟩
def q256 : Cell := ⟨false,false,true,62,250,28,w0373,w0373⟩
def q257 : Cell := ⟨false,false,true,63,32,26,w0374,w0374⟩
def q258 : Cell := ⟨false,false,true,64,32,24,w0375,w0375⟩
def q259 : Cell := ⟨false,false,true,65,100,23,w0376,w0376⟩
def q260 : Cell := ⟨false,false,true,66,32,21,w0377,w0377⟩
def q261 : Cell := ⟨false,false,true,67,100,20,w0378,w0378⟩
def q262 : Cell := ⟨false,false,true,80,250,5,w0379,w0379⟩
def q263 : Cell := ⟨false,false,true,81,32,4,w0380,w0380⟩
def q264 : Cell := ⟨false,false,true,82,2000,4,w0381,w0381⟩
def q265 : Cell := ⟨false,false,true,83,32,3,w0382,w0382⟩
def q266 : Cell := ⟨false,false,true,84,32,2,w0383,w0383⟩
def q267 : Cell := ⟨false,false,true,85,32,2,w0384,w0384⟩
def q268 : Cell := ⟨false,false,true,86,250,2,w0385,w0385⟩
def q269 : Cell := ⟨false,false,true,87,32,1,w0386,w0386⟩
def q270 : Cell := ⟨false,false,true,88,100,1,w0387,w0387⟩
def q271 : Cell := ⟨false,false,true,89,32,0,w0388,w0388⟩
def q272 : Cell := ⟨false,false,true,90,32,0,w0389,w0389⟩
def g09 : List Cell := [q247,q248,q249,q250,q251,q252,q253,q254,q255,q256,q257,q258,q259,q260,q261,q262,q263,q264,q265,q266,q267,q268,q269,q270,q271,q272]
def stagereg2 : Stage := ⟨oldreg2,livereg2,g08 ++ g09⟩
def endreg2 : Rows := ⟨0xffffff00fffffffff8007fffffffffffffff,0xfffffffffffff80000000000000000000000,0x0,0x0,0x0,0x0⟩
def oldreg3 : Rows := ⟨0xffffff00fffffffff8007fffffffffffffff,0xfffffffffffff80000000000000000000000,0x0,0x0,0x0,0x0⟩
def livereg3 : Rows := ⟨0xfffffffffffffffe003fffffffff01ffffffffffff01fffffffff800ffffffffffffffff,0x3ffffffffffffffffffffffffff80000000000000000000000,0x0,0x0,0x0,0x0⟩
def q273 : Cell := ⟨false,false,false,0,100,109,w0390,w0391⟩
def q274 : Cell := ⟨false,false,false,1,32,106,w0392,w0393⟩
def q275 : Cell := ⟨false,false,false,2,250,106,w0394,w0395⟩
def q276 : Cell := ⟨false,false,false,3,100,106,w0396,w0397⟩
def q277 : Cell := ⟨false,false,false,4,32,108,w0398,w0399⟩
def q278 : Cell := ⟨false,false,false,5,32,108,w0398,w0399⟩
def q279 : Cell := ⟨false,false,false,6,32,108,w0398,w0399⟩
def q280 : Cell := ⟨false,false,false,7,500,108,w0400,w0401⟩
def q281 : Cell := ⟨false,false,false,8,32,112,w0402,w0403⟩
def q282 : Cell := ⟨false,false,false,9,32,112,w0402,w0403⟩
def q283 : Cell := ⟨false,false,false,10,32,112,w0402,w0403⟩
def q284 : Cell := ⟨false,false,false,11,32,112,w0402,w0403⟩
def q285 : Cell := ⟨false,false,false,12,1000,117,w0404,w0405⟩
def q286 : Cell := ⟨false,false,false,13,250,118,w0406,w0407⟩
def q287 : Cell := ⟨false,false,false,14,500,119,w0408,w0409⟩
def q288 : Cell := ⟨false,false,false,15,500,120,w0410,w0411⟩
def q289 : Cell := ⟨false,false,false,16,500,121,w0412,w0413⟩
def q290 : Cell := ⟨false,false,false,17,100,123,w0414,w0415⟩
def q291 : Cell := ⟨false,false,false,18,32,123,w0416,w0417⟩
def q292 : Cell := ⟨false,false,false,19,32,123,w0416,w0417⟩
def q293 : Cell := ⟨false,false,false,20,32,123,w0416,w0417⟩
def q294 : Cell := ⟨false,false,false,21,32,123,w0416,w0417⟩
def q295 : Cell := ⟨false,false,false,22,32,123,w0416,w0417⟩
def q296 : Cell := ⟨false,false,false,23,32,123,w0416,w0417⟩
def q297 : Cell := ⟨false,false,false,24,32,123,w0416,w0417⟩
def q298 : Cell := ⟨false,false,false,25,32,123,w0416,w0417⟩
def q299 : Cell := ⟨false,false,false,26,32,123,w0416,w0417⟩
def q300 : Cell := ⟨false,false,false,27,32,131,w0418,w0419⟩
def q301 : Cell := ⟨false,false,false,28,100,131,w0420,w0421⟩
def q302 : Cell := ⟨false,false,false,29,500,132,w0422,w0423⟩
def q303 : Cell := ⟨false,false,false,30,32,132,w0424,w0425⟩
def q304 : Cell := ⟨false,false,false,31,32,133,w0426,w0427⟩
def g10 : List Cell := [q273,q274,q275,q276,q277,q278,q279,q280,q281,q282,q283,q284,q285,q286,q287,q288,q289,q290,q291,q292,q293,q294,q295,q296,q297,q298,q299,q300,q301,q302,q303,q304]
def q305 : Cell := ⟨false,false,false,32,100,134,w0428,w0429⟩
def q306 : Cell := ⟨false,false,false,33,32,134,w0430,w0431⟩
def q307 : Cell := ⟨false,false,false,34,32,135,w0432,w0433⟩
def q308 : Cell := ⟨false,false,false,35,500,136,w0434,w0435⟩
def q309 : Cell := ⟨false,false,false,36,100,136,w0436,w0437⟩
def q310 : Cell := ⟨false,false,false,37,100,137,w0438,w0439⟩
def q311 : Cell := ⟨false,false,false,38,250,137,w0440,w0441⟩
def q312 : Cell := ⟨false,false,false,39,250,138,w0442,w0443⟩
def q313 : Cell := ⟨false,false,false,40,100,138,w0444,w0445⟩
def q314 : Cell := ⟨false,false,false,41,32,138,w0446,w0447⟩
def q315 : Cell := ⟨false,false,false,42,500,139,w0448,w0449⟩
def q316 : Cell := ⟨false,false,false,43,32,139,w0450,w0451⟩
def q317 : Cell := ⟨false,false,false,44,32,139,w0452,w0453⟩
def q318 : Cell := ⟨false,false,false,45,32,139,w0454,w0455⟩
def q319 : Cell := ⟨false,false,false,46,32,140,w0456,w0457⟩
def q320 : Cell := ⟨false,false,false,47,100,140,w0458,w0459⟩
def q321 : Cell := ⟨false,false,false,48,100,140,w0460,w0461⟩
def q322 : Cell := ⟨false,false,false,49,32,140,w0462,w0463⟩
def q323 : Cell := ⟨false,false,false,50,100,140,w0464,w0465⟩
def q324 : Cell := ⟨false,false,false,51,32,140,w0466,w0467⟩
def q325 : Cell := ⟨false,false,false,52,100,140,w0468,w0469⟩
def q326 : Cell := ⟨false,false,false,53,100,140,w0470,w0471⟩
def q327 : Cell := ⟨false,false,false,54,100,140,w0472,w0473⟩
def q328 : Cell := ⟨false,false,false,55,100,140,w0474,w0475⟩
def q329 : Cell := ⟨false,false,false,56,1000,140,w0476,w0477⟩
def q330 : Cell := ⟨false,false,false,57,100,139,w0478,w0479⟩
def q331 : Cell := ⟨false,false,false,58,32,139,w0480,w0481⟩
def q332 : Cell := ⟨false,false,false,59,250,139,w0482,w0483⟩
def q333 : Cell := ⟨false,false,false,60,250,139,w0484,w0485⟩
def q334 : Cell := ⟨false,false,false,61,32,138,w0486,w0487⟩
def q335 : Cell := ⟨false,false,false,62,32,138,w0488,w0489⟩
def q336 : Cell := ⟨false,false,false,75,32,131,w0490,w0491⟩
def g11 : List Cell := [q305,q306,q307,q308,q309,q310,q311,q312,q313,q314,q315,q316,q317,q318,q319,q320,q321,q322,q323,q324,q325,q326,q327,q328,q329,q330,q331,q332,q333,q334,q335,q336]
def q337 : Cell := ⟨false,false,false,76,100,130,w0492,w0493⟩
def q338 : Cell := ⟨false,false,false,77,32,129,w0494,w0495⟩
def q339 : Cell := ⟨false,false,false,78,500,136,w0496,w0497⟩
def q340 : Cell := ⟨false,false,false,79,100,134,w0498,w0499⟩
def q341 : Cell := ⟨false,false,false,80,250,132,w0500,w0501⟩
def q342 : Cell := ⟨false,false,false,81,32,130,w0502,w0503⟩
def q343 : Cell := ⟨false,false,false,82,100,128,w0504,w0505⟩
def q344 : Cell := ⟨false,false,false,83,100,126,w0506,w0507⟩
def q345 : Cell := ⟨false,false,false,84,100,124,w0508,w0509⟩
def q346 : Cell := ⟨false,false,false,85,100,123,w0510,w0511⟩
def q347 : Cell := ⟨false,false,false,86,250,122,w0512,w0513⟩
def q348 : Cell := ⟨false,false,false,87,100,121,w0514,w0515⟩
def q349 : Cell := ⟨false,false,false,88,100,120,w0516,w0517⟩
def q350 : Cell := ⟨false,false,false,89,32,119,w0518,w0519⟩
def q351 : Cell := ⟨false,false,false,90,250,119,w0520,w0521⟩
def q352 : Cell := ⟨false,false,false,91,250,118,w0522,w0523⟩
def q353 : Cell := ⟨false,false,false,92,100,117,w0524,w0525⟩
def q354 : Cell := ⟨false,false,false,93,32,116,w0526,w0527⟩
def q355 : Cell := ⟨false,false,false,94,32,115,w0528,w0529⟩
def q356 : Cell := ⟨false,false,false,95,500,115,w0530,w0531⟩
def q357 : Cell := ⟨false,false,false,96,250,114,w0532,w0533⟩
def q358 : Cell := ⟨false,false,false,97,32,113,w0534,w0535⟩
def q359 : Cell := ⟨false,false,false,98,32,112,w0536,w0537⟩
def q360 : Cell := ⟨false,false,false,99,32,111,w0538,w0539⟩
def q361 : Cell := ⟨false,false,false,100,32,110,w0540,w0541⟩
def q362 : Cell := ⟨false,false,false,101,250,110,w0542,w0543⟩
def q363 : Cell := ⟨false,false,false,102,100,109,w0544,w0545⟩
def q364 : Cell := ⟨false,false,false,103,100,108,w0546,w0547⟩
def q365 : Cell := ⟨false,false,false,104,250,107,w0548,w0549⟩
def q366 : Cell := ⟨false,false,false,105,100,106,w0550,w0551⟩
def q367 : Cell := ⟨false,false,false,106,100,106,w0550,w0551⟩
def q368 : Cell := ⟨false,false,false,107,32,106,w0552,w0553⟩
def g12 : List Cell := [q337,q338,q339,q340,q341,q342,q343,q344,q345,q346,q347,q348,q349,q350,q351,q352,q353,q354,q355,q356,q357,q358,q359,q360,q361,q362,q363,q364,q365,q366,q367,q368]
def q369 : Cell := ⟨false,false,false,108,32,599,w0554,w0554⟩
def q370 : Cell := ⟨false,false,false,109,32,599,w0554,w0554⟩
def q371 : Cell := ⟨false,false,false,110,32,599,w0554,w0554⟩
def q372 : Cell := ⟨false,false,false,111,32,599,w0554,w0554⟩
def q373 : Cell := ⟨false,false,false,120,32,668,w0555,w0555⟩
def q374 : Cell := ⟨false,false,false,121,32,668,w0555,w0555⟩
def q375 : Cell := ⟨false,false,false,122,32,668,w0555,w0555⟩
def q376 : Cell := ⟨false,false,false,123,32,668,w0555,w0555⟩
def q377 : Cell := ⟨false,false,false,124,32,668,w0555,w0555⟩
def q378 : Cell := ⟨false,false,false,125,32,668,w0555,w0555⟩
def q379 : Cell := ⟨false,false,false,126,32,668,w0555,w0555⟩
def q380 : Cell := ⟨false,false,false,127,32,668,w0555,w0555⟩
def q381 : Cell := ⟨false,false,false,128,32,668,w0555,w0555⟩
def q382 : Cell := ⟨false,false,false,129,32,668,w0555,w0555⟩
def q383 : Cell := ⟨false,false,false,130,32,668,w0555,w0555⟩
def q384 : Cell := ⟨false,false,false,131,32,668,w0555,w0555⟩
def q385 : Cell := ⟨false,false,false,132,32,668,w0555,w0555⟩
def q386 : Cell := ⟨false,false,false,133,32,668,w0555,w0555⟩
def q387 : Cell := ⟨false,false,false,134,32,668,w0555,w0555⟩
def q388 : Cell := ⟨false,false,false,135,32,668,w0555,w0555⟩
def q389 : Cell := ⟨false,false,false,136,32,668,w0555,w0555⟩
def q390 : Cell := ⟨false,false,false,137,32,668,w0555,w0555⟩
def q391 : Cell := ⟨false,false,false,138,32,668,w0555,w0555⟩
def q392 : Cell := ⟨false,false,false,139,32,668,w0555,w0555⟩
def q393 : Cell := ⟨false,false,false,140,32,668,w0555,w0555⟩
def q394 : Cell := ⟨false,false,false,141,32,668,w0555,w0555⟩
def q395 : Cell := ⟨false,false,false,142,32,668,w0555,w0555⟩
def q396 : Cell := ⟨false,false,false,143,32,668,w0555,w0555⟩
def q397 : Cell := ⟨false,false,true,91,32,111,w0556,w0556⟩
def q398 : Cell := ⟨false,false,true,92,32,111,w0556,w0556⟩
def q399 : Cell := ⟨false,false,true,93,32,111,w0556,w0556⟩
def q400 : Cell := ⟨false,false,true,94,32,111,w0556,w0556⟩
def g13 : List Cell := [q369,q370,q371,q372,q373,q374,q375,q376,q377,q378,q379,q380,q381,q382,q383,q384,q385,q386,q387,q388,q389,q390,q391,q392,q393,q394,q395,q396,q397,q398,q399,q400]
def q401 : Cell := ⟨false,false,true,95,32,111,w0556,w0556⟩
def q402 : Cell := ⟨false,false,true,96,32,111,w0556,w0556⟩
def q403 : Cell := ⟨false,false,true,97,32,111,w0556,w0556⟩
def q404 : Cell := ⟨false,false,true,98,32,111,w0556,w0556⟩
def q405 : Cell := ⟨false,false,true,99,32,111,w0556,w0556⟩
def q406 : Cell := ⟨false,false,true,100,32,111,w0556,w0556⟩
def q407 : Cell := ⟨false,false,true,101,32,111,w0556,w0556⟩
def q408 : Cell := ⟨false,false,true,102,32,111,w0556,w0556⟩
def q409 : Cell := ⟨false,false,true,103,32,111,w0556,w0556⟩
def q410 : Cell := ⟨false,false,true,104,32,111,w0556,w0556⟩
def q411 : Cell := ⟨false,false,true,105,32,111,w0556,w0556⟩
def q412 : Cell := ⟨false,false,true,106,32,111,w0556,w0556⟩
def q413 : Cell := ⟨false,false,true,107,32,111,w0556,w0556⟩
def q414 : Cell := ⟨false,false,true,108,32,111,w0556,w0556⟩
def q415 : Cell := ⟨false,false,true,109,32,111,w0556,w0556⟩
def q416 : Cell := ⟨false,false,true,110,32,111,w0556,w0556⟩
def q417 : Cell := ⟨false,false,true,111,32,111,w0556,w0556⟩
def q418 : Cell := ⟨false,false,true,112,32,111,w0556,w0556⟩
def q419 : Cell := ⟨false,false,true,113,32,111,w0556,w0556⟩
def q420 : Cell := ⟨false,false,true,114,32,111,w0556,w0556⟩
def q421 : Cell := ⟨false,false,true,115,32,111,w0556,w0556⟩
def q422 : Cell := ⟨false,false,true,116,32,111,w0556,w0556⟩
def q423 : Cell := ⟨false,false,true,117,32,111,w0556,w0556⟩
def q424 : Cell := ⟨false,false,true,118,32,111,w0556,w0556⟩
def q425 : Cell := ⟨false,false,true,119,32,111,w0556,w0556⟩
def q426 : Cell := ⟨false,false,true,120,32,111,w0556,w0556⟩
def q427 : Cell := ⟨false,false,true,121,32,111,w0556,w0556⟩
def q428 : Cell := ⟨false,false,true,122,32,111,w0556,w0556⟩
def q429 : Cell := ⟨false,false,true,123,32,111,w0556,w0556⟩
def q430 : Cell := ⟨false,false,true,124,32,111,w0556,w0556⟩
def q431 : Cell := ⟨false,false,true,125,32,111,w0556,w0556⟩
def q432 : Cell := ⟨false,false,true,126,32,111,w0556,w0556⟩
def g14 : List Cell := [q401,q402,q403,q404,q405,q406,q407,q408,q409,q410,q411,q412,q413,q414,q415,q416,q417,q418,q419,q420,q421,q422,q423,q424,q425,q426,q427,q428,q429,q430,q431,q432]
def q433 : Cell := ⟨false,false,true,127,32,111,w0556,w0556⟩
def q434 : Cell := ⟨false,false,true,128,32,111,w0556,w0556⟩
def q435 : Cell := ⟨false,false,true,129,32,111,w0556,w0556⟩
def q436 : Cell := ⟨false,false,true,130,32,111,w0556,w0556⟩
def q437 : Cell := ⟨false,false,true,131,32,111,w0556,w0556⟩
def q438 : Cell := ⟨false,false,true,132,32,111,w0556,w0556⟩
def q439 : Cell := ⟨false,false,true,133,32,111,w0556,w0556⟩
def q440 : Cell := ⟨false,false,true,134,32,111,w0556,w0556⟩
def q441 : Cell := ⟨false,false,true,135,32,111,w0556,w0556⟩
def q442 : Cell := ⟨false,false,true,136,32,111,w0556,w0556⟩
def q443 : Cell := ⟨false,false,true,137,32,111,w0556,w0556⟩
def q444 : Cell := ⟨false,false,true,138,32,111,w0556,w0556⟩
def q445 : Cell := ⟨false,false,true,139,32,111,w0556,w0556⟩
def q446 : Cell := ⟨false,false,true,140,32,111,w0556,w0556⟩
def q447 : Cell := ⟨false,false,true,141,32,111,w0556,w0556⟩
def q448 : Cell := ⟨false,false,true,142,32,111,w0556,w0556⟩
def q449 : Cell := ⟨false,false,true,143,32,111,w0556,w0556⟩
def g15 : List Cell := [q433,q434,q435,q436,q437,q438,q439,q440,q441,q442,q443,q444,q445,q446,q447,q448,q449]
def stagereg3 : Stage := ⟨oldreg3,livereg3,g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15⟩
def endreg3 : Rows := ⟨0x0,0x0,0x0,0x0,0x0,0x0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q000_ok : cellCertified false livegap0 q000=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q001_ok : cellCertified false livegap0 q001=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q002_ok : cellCertified false livegap0 q002=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q003_ok : cellCertified false livegap0 q003=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q004_ok : cellCertified false livegap0 q004=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q005_ok : cellCertified false livegap0 q005=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q006_ok : cellCertified false livegap0 q006=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q007_ok : cellCertified false livegap0 q007=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q008_ok : cellCertified false livegap0 q008=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q009_ok : cellCertified false livegap0 q009=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q010_ok : cellCertified false livegap0 q010=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q011_ok : cellCertified false livegap0 q011=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q012_ok : cellCertified false livegap0 q012=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q013_ok : cellCertified false livegap0 q013=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q014_ok : cellCertified false livegap0 q014=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q015_ok : cellCertified false livegap0 q015=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q016_ok : cellCertified false livegap0 q016=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q017_ok : cellCertified false livegap0 q017=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q018_ok : cellCertified false livegap0 q018=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q019_ok : cellCertified false livegap0 q019=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q020_ok : cellCertified false livegap0 q020=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q021_ok : cellCertified false livegap0 q021=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q022_ok : cellCertified false livegap0 q022=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q023_ok : cellCertified false livegap0 q023=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q024_ok : cellCertified false livegap0 q024=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q025_ok : cellCertified false livegap0 q025=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q026_ok : cellCertified false livegap0 q026=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q027_ok : cellCertified false livegap0 q027=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q028_ok : cellCertified false livegap0 q028=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q029_ok : cellCertified false livegap0 q029=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q030_ok : cellCertified false livegap0 q030=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q031_ok : cellCertified false livegap0 q031=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g00_ok : g00.all (cellCertified false livegap0)=true := by
  simp only [g00,List.all_cons,List.all_nil,Bool.true_and,q000_ok,q001_ok,q002_ok,q003_ok,q004_ok,q005_ok,q006_ok,q007_ok,q008_ok,q009_ok,q010_ok,q011_ok,q012_ok,q013_ok,q014_ok,q015_ok,q016_ok,q017_ok,q018_ok,q019_ok,q020_ok,q021_ok,q022_ok,q023_ok,q024_ok,q025_ok,q026_ok,q027_ok,q028_ok,q029_ok,q030_ok,q031_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q032_ok : cellCertified false livegap0 q032=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q033_ok : cellCertified false livegap0 q033=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q034_ok : cellCertified false livegap0 q034=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q035_ok : cellCertified false livegap0 q035=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q036_ok : cellCertified false livegap0 q036=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q037_ok : cellCertified false livegap0 q037=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q038_ok : cellCertified false livegap0 q038=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q039_ok : cellCertified false livegap0 q039=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q040_ok : cellCertified false livegap0 q040=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q041_ok : cellCertified false livegap0 q041=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q042_ok : cellCertified false livegap0 q042=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q043_ok : cellCertified false livegap0 q043=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q044_ok : cellCertified false livegap0 q044=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q045_ok : cellCertified false livegap0 q045=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q046_ok : cellCertified false livegap0 q046=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q047_ok : cellCertified false livegap0 q047=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q048_ok : cellCertified false livegap0 q048=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q049_ok : cellCertified false livegap0 q049=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q050_ok : cellCertified false livegap0 q050=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q051_ok : cellCertified false livegap0 q051=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q052_ok : cellCertified false livegap0 q052=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q053_ok : cellCertified false livegap0 q053=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q054_ok : cellCertified false livegap0 q054=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q055_ok : cellCertified false livegap0 q055=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q056_ok : cellCertified false livegap0 q056=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q057_ok : cellCertified false livegap0 q057=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q058_ok : cellCertified false livegap0 q058=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q059_ok : cellCertified false livegap0 q059=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q060_ok : cellCertified false livegap0 q060=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q061_ok : cellCertified false livegap0 q061=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q062_ok : cellCertified false livegap0 q062=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q063_ok : cellCertified false livegap0 q063=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g01_ok : g01.all (cellCertified false livegap0)=true := by
  simp only [g01,List.all_cons,List.all_nil,Bool.true_and,q032_ok,q033_ok,q034_ok,q035_ok,q036_ok,q037_ok,q038_ok,q039_ok,q040_ok,q041_ok,q042_ok,q043_ok,q044_ok,q045_ok,q046_ok,q047_ok,q048_ok,q049_ok,q050_ok,q051_ok,q052_ok,q053_ok,q054_ok,q055_ok,q056_ok,q057_ok,q058_ok,q059_ok,q060_ok,q061_ok,q062_ok,q063_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q064_ok : cellCertified false livegap0 q064=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q065_ok : cellCertified false livegap0 q065=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q066_ok : cellCertified false livegap0 q066=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q067_ok : cellCertified false livegap0 q067=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q068_ok : cellCertified false livegap0 q068=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q069_ok : cellCertified false livegap0 q069=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q070_ok : cellCertified false livegap0 q070=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q071_ok : cellCertified false livegap0 q071=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q072_ok : cellCertified false livegap0 q072=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q073_ok : cellCertified false livegap0 q073=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q074_ok : cellCertified false livegap0 q074=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q075_ok : cellCertified false livegap0 q075=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q076_ok : cellCertified false livegap0 q076=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q077_ok : cellCertified false livegap0 q077=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q078_ok : cellCertified false livegap0 q078=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q079_ok : cellCertified false livegap0 q079=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q080_ok : cellCertified false livegap0 q080=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q081_ok : cellCertified false livegap0 q081=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q082_ok : cellCertified false livegap0 q082=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q083_ok : cellCertified false livegap0 q083=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q084_ok : cellCertified false livegap0 q084=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q085_ok : cellCertified false livegap0 q085=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q086_ok : cellCertified false livegap0 q086=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q087_ok : cellCertified false livegap0 q087=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q088_ok : cellCertified false livegap0 q088=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q089_ok : cellCertified false livegap0 q089=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q090_ok : cellCertified false livegap0 q090=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q091_ok : cellCertified false livegap0 q091=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q092_ok : cellCertified false livegap0 q092=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q093_ok : cellCertified false livegap0 q093=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q094_ok : cellCertified false livegap0 q094=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q095_ok : cellCertified false livegap0 q095=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g02_ok : g02.all (cellCertified false livegap0)=true := by
  simp only [g02,List.all_cons,List.all_nil,Bool.true_and,q064_ok,q065_ok,q066_ok,q067_ok,q068_ok,q069_ok,q070_ok,q071_ok,q072_ok,q073_ok,q074_ok,q075_ok,q076_ok,q077_ok,q078_ok,q079_ok,q080_ok,q081_ok,q082_ok,q083_ok,q084_ok,q085_ok,q086_ok,q087_ok,q088_ok,q089_ok,q090_ok,q091_ok,q092_ok,q093_ok,q094_ok,q095_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q096_ok : cellCertified false livegap0 q096=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q097_ok : cellCertified false livegap0 q097=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q098_ok : cellCertified false livegap0 q098=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q099_ok : cellCertified false livegap0 q099=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q100_ok : cellCertified false livegap0 q100=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q101_ok : cellCertified false livegap0 q101=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q102_ok : cellCertified false livegap0 q102=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q103_ok : cellCertified false livegap0 q103=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q104_ok : cellCertified false livegap0 q104=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q105_ok : cellCertified false livegap0 q105=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q106_ok : cellCertified false livegap0 q106=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q107_ok : cellCertified false livegap0 q107=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q108_ok : cellCertified false livegap0 q108=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q109_ok : cellCertified false livegap0 q109=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q110_ok : cellCertified false livegap0 q110=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q111_ok : cellCertified false livegap0 q111=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q112_ok : cellCertified false livegap0 q112=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q113_ok : cellCertified false livegap0 q113=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q114_ok : cellCertified false livegap0 q114=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q115_ok : cellCertified false livegap0 q115=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q116_ok : cellCertified false livegap0 q116=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q117_ok : cellCertified false livegap0 q117=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q118_ok : cellCertified false livegap0 q118=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q119_ok : cellCertified false livegap0 q119=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q120_ok : cellCertified false livegap0 q120=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q121_ok : cellCertified false livegap0 q121=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q122_ok : cellCertified false livegap0 q122=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q123_ok : cellCertified false livegap0 q123=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q124_ok : cellCertified false livegap0 q124=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q125_ok : cellCertified false livegap0 q125=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q126_ok : cellCertified false livegap0 q126=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q127_ok : cellCertified false livegap0 q127=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g03_ok : g03.all (cellCertified false livegap0)=true := by
  simp only [g03,List.all_cons,List.all_nil,Bool.true_and,q096_ok,q097_ok,q098_ok,q099_ok,q100_ok,q101_ok,q102_ok,q103_ok,q104_ok,q105_ok,q106_ok,q107_ok,q108_ok,q109_ok,q110_ok,q111_ok,q112_ok,q113_ok,q114_ok,q115_ok,q116_ok,q117_ok,q118_ok,q119_ok,q120_ok,q121_ok,q122_ok,q123_ok,q124_ok,q125_ok,q126_ok,q127_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q128_ok : cellCertified false livegap0 q128=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q129_ok : cellCertified false livegap0 q129=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q130_ok : cellCertified false livegap0 q130=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q131_ok : cellCertified false livegap0 q131=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q132_ok : cellCertified false livegap0 q132=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q133_ok : cellCertified false livegap0 q133=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q134_ok : cellCertified false livegap0 q134=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q135_ok : cellCertified false livegap0 q135=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q136_ok : cellCertified false livegap0 q136=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q137_ok : cellCertified false livegap0 q137=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q138_ok : cellCertified false livegap0 q138=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q139_ok : cellCertified false livegap0 q139=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q140_ok : cellCertified false livegap0 q140=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q141_ok : cellCertified false livegap0 q141=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q142_ok : cellCertified false livegap0 q142=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q143_ok : cellCertified false livegap0 q143=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q144_ok : cellCertified false livegap0 q144=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q145_ok : cellCertified false livegap0 q145=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q146_ok : cellCertified false livegap0 q146=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q147_ok : cellCertified false livegap0 q147=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q148_ok : cellCertified false livegap0 q148=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q149_ok : cellCertified false livegap0 q149=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q150_ok : cellCertified false livegap0 q150=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q151_ok : cellCertified false livegap0 q151=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q152_ok : cellCertified false livegap0 q152=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q153_ok : cellCertified false livegap0 q153=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q154_ok : cellCertified false livegap0 q154=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q155_ok : cellCertified false livegap0 q155=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q156_ok : cellCertified false livegap0 q156=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q157_ok : cellCertified false livegap0 q157=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q158_ok : cellCertified false livegap0 q158=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q159_ok : cellCertified false livegap0 q159=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g04_ok : g04.all (cellCertified false livegap0)=true := by
  simp only [g04,List.all_cons,List.all_nil,Bool.true_and,q128_ok,q129_ok,q130_ok,q131_ok,q132_ok,q133_ok,q134_ok,q135_ok,q136_ok,q137_ok,q138_ok,q139_ok,q140_ok,q141_ok,q142_ok,q143_ok,q144_ok,q145_ok,q146_ok,q147_ok,q148_ok,q149_ok,q150_ok,q151_ok,q152_ok,q153_ok,q154_ok,q155_ok,q156_ok,q157_ok,q158_ok,q159_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q160_ok : cellCertified false livegap0 q160=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q161_ok : cellCertified false livegap0 q161=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g05_ok : g05.all (cellCertified false livegap0)=true := by
  simp only [g05,List.all_cons,List.all_nil,Bool.true_and,q160_ok,q161_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q162_ok : cellCertified false livereg0 q162=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q163_ok : cellCertified false livereg0 q163=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q164_ok : cellCertified false livereg0 q164=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q165_ok : cellCertified false livereg0 q165=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q166_ok : cellCertified false livereg0 q166=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q167_ok : cellCertified false livereg0 q167=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q168_ok : cellCertified false livereg0 q168=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q169_ok : cellCertified false livereg0 q169=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q170_ok : cellCertified false livereg0 q170=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q171_ok : cellCertified false livereg0 q171=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q172_ok : cellCertified false livereg0 q172=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q173_ok : cellCertified false livereg0 q173=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q174_ok : cellCertified false livereg0 q174=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q175_ok : cellCertified false livereg0 q175=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q176_ok : cellCertified false livereg0 q176=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q177_ok : cellCertified false livereg0 q177=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q178_ok : cellCertified false livereg0 q178=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q179_ok : cellCertified false livereg0 q179=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q180_ok : cellCertified false livereg0 q180=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q181_ok : cellCertified false livereg0 q181=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q182_ok : cellCertified false livereg0 q182=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q183_ok : cellCertified false livereg0 q183=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q184_ok : cellCertified false livereg0 q184=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q185_ok : cellCertified false livereg0 q185=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q186_ok : cellCertified false livereg0 q186=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g06_ok : g06.all (cellCertified false livereg0)=true := by
  simp only [g06,List.all_cons,List.all_nil,Bool.true_and,q162_ok,q163_ok,q164_ok,q165_ok,q166_ok,q167_ok,q168_ok,q169_ok,q170_ok,q171_ok,q172_ok,q173_ok,q174_ok,q175_ok,q176_ok,q177_ok,q178_ok,q179_ok,q180_ok,q181_ok,q182_ok,q183_ok,q184_ok,q185_ok,q186_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q187_ok : cellCertified false livereg1 q187=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q188_ok : cellCertified false livereg1 q188=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q189_ok : cellCertified false livereg1 q189=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q190_ok : cellCertified false livereg1 q190=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q191_ok : cellCertified false livereg1 q191=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q192_ok : cellCertified false livereg1 q192=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q193_ok : cellCertified false livereg1 q193=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q194_ok : cellCertified false livereg1 q194=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q195_ok : cellCertified false livereg1 q195=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q196_ok : cellCertified false livereg1 q196=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q197_ok : cellCertified false livereg1 q197=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q198_ok : cellCertified false livereg1 q198=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q199_ok : cellCertified false livereg1 q199=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q200_ok : cellCertified false livereg1 q200=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q201_ok : cellCertified false livereg1 q201=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q202_ok : cellCertified false livereg1 q202=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q203_ok : cellCertified false livereg1 q203=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q204_ok : cellCertified false livereg1 q204=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q205_ok : cellCertified false livereg1 q205=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q206_ok : cellCertified false livereg1 q206=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q207_ok : cellCertified false livereg1 q207=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q208_ok : cellCertified false livereg1 q208=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q209_ok : cellCertified false livereg1 q209=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q210_ok : cellCertified false livereg1 q210=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q211_ok : cellCertified false livereg1 q211=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q212_ok : cellCertified false livereg1 q212=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q213_ok : cellCertified false livereg1 q213=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q214_ok : cellCertified false livereg1 q214=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g07_ok : g07.all (cellCertified false livereg1)=true := by
  simp only [g07,List.all_cons,List.all_nil,Bool.true_and,q187_ok,q188_ok,q189_ok,q190_ok,q191_ok,q192_ok,q193_ok,q194_ok,q195_ok,q196_ok,q197_ok,q198_ok,q199_ok,q200_ok,q201_ok,q202_ok,q203_ok,q204_ok,q205_ok,q206_ok,q207_ok,q208_ok,q209_ok,q210_ok,q211_ok,q212_ok,q213_ok,q214_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q215_ok : cellCertified false livereg2 q215=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q216_ok : cellCertified false livereg2 q216=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q217_ok : cellCertified false livereg2 q217=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q218_ok : cellCertified false livereg2 q218=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q219_ok : cellCertified false livereg2 q219=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q220_ok : cellCertified false livereg2 q220=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q221_ok : cellCertified false livereg2 q221=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q222_ok : cellCertified false livereg2 q222=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q223_ok : cellCertified false livereg2 q223=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q224_ok : cellCertified false livereg2 q224=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q225_ok : cellCertified false livereg2 q225=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q226_ok : cellCertified false livereg2 q226=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q227_ok : cellCertified false livereg2 q227=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q228_ok : cellCertified false livereg2 q228=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q229_ok : cellCertified false livereg2 q229=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q230_ok : cellCertified false livereg2 q230=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q231_ok : cellCertified false livereg2 q231=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q232_ok : cellCertified false livereg2 q232=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q233_ok : cellCertified false livereg2 q233=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q234_ok : cellCertified false livereg2 q234=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q235_ok : cellCertified false livereg2 q235=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q236_ok : cellCertified false livereg2 q236=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q237_ok : cellCertified false livereg2 q237=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q238_ok : cellCertified false livereg2 q238=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q239_ok : cellCertified false livereg2 q239=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q240_ok : cellCertified false livereg2 q240=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q241_ok : cellCertified false livereg2 q241=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q242_ok : cellCertified false livereg2 q242=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q243_ok : cellCertified false livereg2 q243=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q244_ok : cellCertified false livereg2 q244=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q245_ok : cellCertified false livereg2 q245=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q246_ok : cellCertified false livereg2 q246=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g08_ok : g08.all (cellCertified false livereg2)=true := by
  simp only [g08,List.all_cons,List.all_nil,Bool.true_and,q215_ok,q216_ok,q217_ok,q218_ok,q219_ok,q220_ok,q221_ok,q222_ok,q223_ok,q224_ok,q225_ok,q226_ok,q227_ok,q228_ok,q229_ok,q230_ok,q231_ok,q232_ok,q233_ok,q234_ok,q235_ok,q236_ok,q237_ok,q238_ok,q239_ok,q240_ok,q241_ok,q242_ok,q243_ok,q244_ok,q245_ok,q246_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q247_ok : cellCertified false livereg2 q247=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q248_ok : cellCertified false livereg2 q248=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q249_ok : cellCertified false livereg2 q249=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q250_ok : cellCertified false livereg2 q250=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q251_ok : cellCertified false livereg2 q251=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q252_ok : cellCertified false livereg2 q252=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q253_ok : cellCertified false livereg2 q253=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q254_ok : cellCertified false livereg2 q254=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q255_ok : cellCertified false livereg2 q255=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q256_ok : cellCertified false livereg2 q256=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q257_ok : cellCertified false livereg2 q257=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q258_ok : cellCertified false livereg2 q258=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q259_ok : cellCertified false livereg2 q259=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q260_ok : cellCertified false livereg2 q260=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q261_ok : cellCertified false livereg2 q261=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q262_ok : cellCertified false livereg2 q262=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q263_ok : cellCertified false livereg2 q263=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q264_ok : cellCertified false livereg2 q264=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q265_ok : cellCertified false livereg2 q265=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q266_ok : cellCertified false livereg2 q266=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q267_ok : cellCertified false livereg2 q267=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q268_ok : cellCertified false livereg2 q268=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q269_ok : cellCertified false livereg2 q269=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q270_ok : cellCertified false livereg2 q270=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q271_ok : cellCertified false livereg2 q271=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q272_ok : cellCertified false livereg2 q272=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g09_ok : g09.all (cellCertified false livereg2)=true := by
  simp only [g09,List.all_cons,List.all_nil,Bool.true_and,q247_ok,q248_ok,q249_ok,q250_ok,q251_ok,q252_ok,q253_ok,q254_ok,q255_ok,q256_ok,q257_ok,q258_ok,q259_ok,q260_ok,q261_ok,q262_ok,q263_ok,q264_ok,q265_ok,q266_ok,q267_ok,q268_ok,q269_ok,q270_ok,q271_ok,q272_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q273_ok : cellCertified false livereg3 q273=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q274_ok : cellCertified false livereg3 q274=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q275_ok : cellCertified false livereg3 q275=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q276_ok : cellCertified false livereg3 q276=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q277_ok : cellCertified false livereg3 q277=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q278_ok : cellCertified false livereg3 q278=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q279_ok : cellCertified false livereg3 q279=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q280_ok : cellCertified false livereg3 q280=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q281_ok : cellCertified false livereg3 q281=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q282_ok : cellCertified false livereg3 q282=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q283_ok : cellCertified false livereg3 q283=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q284_ok : cellCertified false livereg3 q284=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q285_ok : cellCertified false livereg3 q285=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q286_ok : cellCertified false livereg3 q286=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q287_ok : cellCertified false livereg3 q287=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q288_ok : cellCertified false livereg3 q288=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q289_ok : cellCertified false livereg3 q289=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q290_ok : cellCertified false livereg3 q290=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q291_ok : cellCertified false livereg3 q291=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q292_ok : cellCertified false livereg3 q292=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q293_ok : cellCertified false livereg3 q293=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q294_ok : cellCertified false livereg3 q294=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q295_ok : cellCertified false livereg3 q295=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q296_ok : cellCertified false livereg3 q296=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q297_ok : cellCertified false livereg3 q297=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q298_ok : cellCertified false livereg3 q298=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q299_ok : cellCertified false livereg3 q299=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q300_ok : cellCertified false livereg3 q300=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q301_ok : cellCertified false livereg3 q301=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q302_ok : cellCertified false livereg3 q302=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q303_ok : cellCertified false livereg3 q303=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q304_ok : cellCertified false livereg3 q304=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g10_ok : g10.all (cellCertified false livereg3)=true := by
  simp only [g10,List.all_cons,List.all_nil,Bool.true_and,q273_ok,q274_ok,q275_ok,q276_ok,q277_ok,q278_ok,q279_ok,q280_ok,q281_ok,q282_ok,q283_ok,q284_ok,q285_ok,q286_ok,q287_ok,q288_ok,q289_ok,q290_ok,q291_ok,q292_ok,q293_ok,q294_ok,q295_ok,q296_ok,q297_ok,q298_ok,q299_ok,q300_ok,q301_ok,q302_ok,q303_ok,q304_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q305_ok : cellCertified false livereg3 q305=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q306_ok : cellCertified false livereg3 q306=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q307_ok : cellCertified false livereg3 q307=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q308_ok : cellCertified false livereg3 q308=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q309_ok : cellCertified false livereg3 q309=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q310_ok : cellCertified false livereg3 q310=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q311_ok : cellCertified false livereg3 q311=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q312_ok : cellCertified false livereg3 q312=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q313_ok : cellCertified false livereg3 q313=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q314_ok : cellCertified false livereg3 q314=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q315_ok : cellCertified false livereg3 q315=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q316_ok : cellCertified false livereg3 q316=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q317_ok : cellCertified false livereg3 q317=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q318_ok : cellCertified false livereg3 q318=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q319_ok : cellCertified false livereg3 q319=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q320_ok : cellCertified false livereg3 q320=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q321_ok : cellCertified false livereg3 q321=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q322_ok : cellCertified false livereg3 q322=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q323_ok : cellCertified false livereg3 q323=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q324_ok : cellCertified false livereg3 q324=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q325_ok : cellCertified false livereg3 q325=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q326_ok : cellCertified false livereg3 q326=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q327_ok : cellCertified false livereg3 q327=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q328_ok : cellCertified false livereg3 q328=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q329_ok : cellCertified false livereg3 q329=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q330_ok : cellCertified false livereg3 q330=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q331_ok : cellCertified false livereg3 q331=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q332_ok : cellCertified false livereg3 q332=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q333_ok : cellCertified false livereg3 q333=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q334_ok : cellCertified false livereg3 q334=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q335_ok : cellCertified false livereg3 q335=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q336_ok : cellCertified false livereg3 q336=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g11_ok : g11.all (cellCertified false livereg3)=true := by
  simp only [g11,List.all_cons,List.all_nil,Bool.true_and,q305_ok,q306_ok,q307_ok,q308_ok,q309_ok,q310_ok,q311_ok,q312_ok,q313_ok,q314_ok,q315_ok,q316_ok,q317_ok,q318_ok,q319_ok,q320_ok,q321_ok,q322_ok,q323_ok,q324_ok,q325_ok,q326_ok,q327_ok,q328_ok,q329_ok,q330_ok,q331_ok,q332_ok,q333_ok,q334_ok,q335_ok,q336_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q337_ok : cellCertified false livereg3 q337=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q338_ok : cellCertified false livereg3 q338=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q339_ok : cellCertified false livereg3 q339=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q340_ok : cellCertified false livereg3 q340=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q341_ok : cellCertified false livereg3 q341=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q342_ok : cellCertified false livereg3 q342=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q343_ok : cellCertified false livereg3 q343=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q344_ok : cellCertified false livereg3 q344=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q345_ok : cellCertified false livereg3 q345=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q346_ok : cellCertified false livereg3 q346=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q347_ok : cellCertified false livereg3 q347=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q348_ok : cellCertified false livereg3 q348=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q349_ok : cellCertified false livereg3 q349=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q350_ok : cellCertified false livereg3 q350=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q351_ok : cellCertified false livereg3 q351=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q352_ok : cellCertified false livereg3 q352=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q353_ok : cellCertified false livereg3 q353=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q354_ok : cellCertified false livereg3 q354=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q355_ok : cellCertified false livereg3 q355=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q356_ok : cellCertified false livereg3 q356=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q357_ok : cellCertified false livereg3 q357=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q358_ok : cellCertified false livereg3 q358=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q359_ok : cellCertified false livereg3 q359=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q360_ok : cellCertified false livereg3 q360=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q361_ok : cellCertified false livereg3 q361=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q362_ok : cellCertified false livereg3 q362=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q363_ok : cellCertified false livereg3 q363=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q364_ok : cellCertified false livereg3 q364=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q365_ok : cellCertified false livereg3 q365=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q366_ok : cellCertified false livereg3 q366=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q367_ok : cellCertified false livereg3 q367=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q368_ok : cellCertified false livereg3 q368=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g12_ok : g12.all (cellCertified false livereg3)=true := by
  simp only [g12,List.all_cons,List.all_nil,Bool.true_and,q337_ok,q338_ok,q339_ok,q340_ok,q341_ok,q342_ok,q343_ok,q344_ok,q345_ok,q346_ok,q347_ok,q348_ok,q349_ok,q350_ok,q351_ok,q352_ok,q353_ok,q354_ok,q355_ok,q356_ok,q357_ok,q358_ok,q359_ok,q360_ok,q361_ok,q362_ok,q363_ok,q364_ok,q365_ok,q366_ok,q367_ok,q368_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q369_ok : cellCertified false livereg3 q369=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q370_ok : cellCertified false livereg3 q370=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q371_ok : cellCertified false livereg3 q371=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q372_ok : cellCertified false livereg3 q372=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q373_ok : cellCertified false livereg3 q373=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q374_ok : cellCertified false livereg3 q374=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q375_ok : cellCertified false livereg3 q375=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q376_ok : cellCertified false livereg3 q376=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q377_ok : cellCertified false livereg3 q377=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q378_ok : cellCertified false livereg3 q378=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q379_ok : cellCertified false livereg3 q379=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q380_ok : cellCertified false livereg3 q380=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q381_ok : cellCertified false livereg3 q381=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q382_ok : cellCertified false livereg3 q382=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q383_ok : cellCertified false livereg3 q383=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q384_ok : cellCertified false livereg3 q384=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q385_ok : cellCertified false livereg3 q385=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q386_ok : cellCertified false livereg3 q386=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q387_ok : cellCertified false livereg3 q387=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q388_ok : cellCertified false livereg3 q388=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q389_ok : cellCertified false livereg3 q389=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q390_ok : cellCertified false livereg3 q390=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q391_ok : cellCertified false livereg3 q391=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q392_ok : cellCertified false livereg3 q392=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q393_ok : cellCertified false livereg3 q393=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q394_ok : cellCertified false livereg3 q394=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q395_ok : cellCertified false livereg3 q395=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q396_ok : cellCertified false livereg3 q396=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q397_ok : cellCertified false livereg3 q397=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q398_ok : cellCertified false livereg3 q398=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q399_ok : cellCertified false livereg3 q399=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q400_ok : cellCertified false livereg3 q400=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g13_ok : g13.all (cellCertified false livereg3)=true := by
  simp only [g13,List.all_cons,List.all_nil,Bool.true_and,q369_ok,q370_ok,q371_ok,q372_ok,q373_ok,q374_ok,q375_ok,q376_ok,q377_ok,q378_ok,q379_ok,q380_ok,q381_ok,q382_ok,q383_ok,q384_ok,q385_ok,q386_ok,q387_ok,q388_ok,q389_ok,q390_ok,q391_ok,q392_ok,q393_ok,q394_ok,q395_ok,q396_ok,q397_ok,q398_ok,q399_ok,q400_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q401_ok : cellCertified false livereg3 q401=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q402_ok : cellCertified false livereg3 q402=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q403_ok : cellCertified false livereg3 q403=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q404_ok : cellCertified false livereg3 q404=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q405_ok : cellCertified false livereg3 q405=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q406_ok : cellCertified false livereg3 q406=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q407_ok : cellCertified false livereg3 q407=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q408_ok : cellCertified false livereg3 q408=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q409_ok : cellCertified false livereg3 q409=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q410_ok : cellCertified false livereg3 q410=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q411_ok : cellCertified false livereg3 q411=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q412_ok : cellCertified false livereg3 q412=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q413_ok : cellCertified false livereg3 q413=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q414_ok : cellCertified false livereg3 q414=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q415_ok : cellCertified false livereg3 q415=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q416_ok : cellCertified false livereg3 q416=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q417_ok : cellCertified false livereg3 q417=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q418_ok : cellCertified false livereg3 q418=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q419_ok : cellCertified false livereg3 q419=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q420_ok : cellCertified false livereg3 q420=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q421_ok : cellCertified false livereg3 q421=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q422_ok : cellCertified false livereg3 q422=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q423_ok : cellCertified false livereg3 q423=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q424_ok : cellCertified false livereg3 q424=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q425_ok : cellCertified false livereg3 q425=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q426_ok : cellCertified false livereg3 q426=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q427_ok : cellCertified false livereg3 q427=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q428_ok : cellCertified false livereg3 q428=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q429_ok : cellCertified false livereg3 q429=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q430_ok : cellCertified false livereg3 q430=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q431_ok : cellCertified false livereg3 q431=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q432_ok : cellCertified false livereg3 q432=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g14_ok : g14.all (cellCertified false livereg3)=true := by
  simp only [g14,List.all_cons,List.all_nil,Bool.true_and,q401_ok,q402_ok,q403_ok,q404_ok,q405_ok,q406_ok,q407_ok,q408_ok,q409_ok,q410_ok,q411_ok,q412_ok,q413_ok,q414_ok,q415_ok,q416_ok,q417_ok,q418_ok,q419_ok,q420_ok,q421_ok,q422_ok,q423_ok,q424_ok,q425_ok,q426_ok,q427_ok,q428_ok,q429_ok,q430_ok,q431_ok,q432_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q433_ok : cellCertified false livereg3 q433=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q434_ok : cellCertified false livereg3 q434=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q435_ok : cellCertified false livereg3 q435=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q436_ok : cellCertified false livereg3 q436=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q437_ok : cellCertified false livereg3 q437=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q438_ok : cellCertified false livereg3 q438=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q439_ok : cellCertified false livereg3 q439=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q440_ok : cellCertified false livereg3 q440=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q441_ok : cellCertified false livereg3 q441=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q442_ok : cellCertified false livereg3 q442=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q443_ok : cellCertified false livereg3 q443=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q444_ok : cellCertified false livereg3 q444=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q445_ok : cellCertified false livereg3 q445=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q446_ok : cellCertified false livereg3 q446=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q447_ok : cellCertified false livereg3 q447=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q448_ok : cellCertified false livereg3 q448=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q449_ok : cellCertified false livereg3 q449=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g15_ok : g15.all (cellCertified false livereg3)=true := by
  simp only [g15,List.all_cons,List.all_nil,Bool.true_and,q433_ok,q434_ok,q435_ok,q436_ok,q437_ok,q438_ok,q439_ok,q440_ok,q441_ok,q442_ok,q443_ok,q444_ok,q445_ok,q446_ok,q447_ok,q448_ok,q449_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covgap0000 : (List.range 144).all (coveredCell false stagegap0 endgap0 false false false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def covgap0001 : (List.range 144).all (coveredCell false stagegap0 endgap0 false false true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covgap0010 : (List.range 144).all (coveredCell false stagegap0 endgap0 false true false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covgap0011 : (List.range 144).all (coveredCell false stagegap0 endgap0 false true true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covgap0100 : (List.range 144).all (coveredCell false stagegap0 endgap0 true false false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def covgap0101 : (List.range 144).all (coveredCell false stagegap0 endgap0 true false true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covgap0110 : (List.range 144).all (coveredCell false stagegap0 endgap0 true true false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covgap0111 : (List.range 144).all (coveredCell false stagegap0 endgap0 true true true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem coveredgap0 : coversStep false stagegap0 endgap0=true := by
  simp only [coversStep,sides,List.all_cons,List.all_nil,Sphere4SmallTable.radius,Bool.true_and,Bool.and_true,↓reduceIte,Bool.false_eq_true,covgap0000,covgap0001,covgap0010,covgap0011,covgap0100,covgap0101,covgap0110,covgap0111]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg0000 : (List.range 144).all (coveredCell false stagereg0 endreg0 false false false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def covreg0001 : (List.range 144).all (coveredCell false stagereg0 endreg0 false false true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg0010 : (List.range 144).all (coveredCell false stagereg0 endreg0 false true false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg0011 : (List.range 144).all (coveredCell false stagereg0 endreg0 false true true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg0100 : (List.range 144).all (coveredCell false stagereg0 endreg0 true false false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def covreg0101 : (List.range 144).all (coveredCell false stagereg0 endreg0 true false true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg0110 : (List.range 144).all (coveredCell false stagereg0 endreg0 true true false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg0111 : (List.range 144).all (coveredCell false stagereg0 endreg0 true true true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem coveredreg0 : coversStep false stagereg0 endreg0=true := by
  simp only [coversStep,sides,List.all_cons,List.all_nil,Sphere4SmallTable.radius,Bool.true_and,Bool.and_true,↓reduceIte,Bool.false_eq_true,covreg0000,covreg0001,covreg0010,covreg0011,covreg0100,covreg0101,covreg0110,covreg0111]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg1000 : (List.range 144).all (coveredCell false stagereg1 endreg1 false false false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def covreg1001 : (List.range 144).all (coveredCell false stagereg1 endreg1 false false true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg1010 : (List.range 144).all (coveredCell false stagereg1 endreg1 false true false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg1011 : (List.range 144).all (coveredCell false stagereg1 endreg1 false true true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg1100 : (List.range 144).all (coveredCell false stagereg1 endreg1 true false false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def covreg1101 : (List.range 144).all (coveredCell false stagereg1 endreg1 true false true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg1110 : (List.range 144).all (coveredCell false stagereg1 endreg1 true true false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg1111 : (List.range 144).all (coveredCell false stagereg1 endreg1 true true true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem coveredreg1 : coversStep false stagereg1 endreg1=true := by
  simp only [coversStep,sides,List.all_cons,List.all_nil,Sphere4SmallTable.radius,Bool.true_and,Bool.and_true,↓reduceIte,Bool.false_eq_true,covreg1000,covreg1001,covreg1010,covreg1011,covreg1100,covreg1101,covreg1110,covreg1111]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg2000 : (List.range 144).all (coveredCell false stagereg2 endreg2 false false false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def covreg2001 : (List.range 144).all (coveredCell false stagereg2 endreg2 false false true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg2010 : (List.range 144).all (coveredCell false stagereg2 endreg2 false true false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg2011 : (List.range 144).all (coveredCell false stagereg2 endreg2 false true true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg2100 : (List.range 144).all (coveredCell false stagereg2 endreg2 true false false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def covreg2101 : (List.range 144).all (coveredCell false stagereg2 endreg2 true false true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg2110 : (List.range 144).all (coveredCell false stagereg2 endreg2 true true false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg2111 : (List.range 144).all (coveredCell false stagereg2 endreg2 true true true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem coveredreg2 : coversStep false stagereg2 endreg2=true := by
  simp only [coversStep,sides,List.all_cons,List.all_nil,Sphere4SmallTable.radius,Bool.true_and,Bool.and_true,↓reduceIte,Bool.false_eq_true,covreg2000,covreg2001,covreg2010,covreg2011,covreg2100,covreg2101,covreg2110,covreg2111]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg3000 : (List.range 144).all (coveredCell false stagereg3 endreg3 false false false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def covreg3001 : (List.range 144).all (coveredCell false stagereg3 endreg3 false false true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg3010 : (List.range 144).all (coveredCell false stagereg3 endreg3 false true false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg3011 : (List.range 144).all (coveredCell false stagereg3 endreg3 false true true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg3100 : (List.range 144).all (coveredCell false stagereg3 endreg3 true false false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def covreg3101 : (List.range 144).all (coveredCell false stagereg3 endreg3 true false true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg3110 : (List.range 144).all (coveredCell false stagereg3 endreg3 true true false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covreg3111 : (List.range 144).all (coveredCell false stagereg3 endreg3 true true true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem coveredreg3 : coversStep false stagereg3 endreg3=true := by
  simp only [coversStep,sides,List.all_cons,List.all_nil,Sphere4SmallTable.radius,Bool.true_and,Bool.and_true,↓reduceIte,Bool.false_eq_true,covreg3000,covreg3001,covreg3010,covreg3011,covreg3100,covreg3101,covreg3110,covreg3111]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem acceptedgap0 : stageCertified false stagegap0=true := by
  simp only [stageCertified,stagegap0,List.all_append,Bool.true_and,g00_ok,g01_ok,g02_ok,g03_ok,g04_ok,g05_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem acceptedreg0 : stageCertified false stagereg0=true := by
  simp only [stageCertified,stagereg0,List.all_append,Bool.true_and,g06_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem acceptedreg1 : stageCertified false stagereg1=true := by
  simp only [stageCertified,stagereg1,List.all_append,Bool.true_and,g07_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem acceptedreg2 : stageCertified false stagereg2=true := by
  simp only [stageCertified,stagereg2,List.all_append,Bool.true_and,g08_ok,g09_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem acceptedreg3 : stageCertified false stagereg3=true := by
  simp only [stageCertified,stagereg3,List.all_append,Bool.true_and,g10_ok,g11_ok,g12_ok,g13_ok,g14_ok,g15_ok]
end Sphere4SmallWitness
end

-- Sphere4SmallFinish
section
open scoped BigOperators
namespace Sphere4SmallFinish
open Sphere4SmallLayers Sphere4SmallPacked Sphere4SmallTable Sphere4SmallStages
open Sphere4SmallPhase Sphere4SmallWitness Sphere4SmallVerifiedBridge
open Sphere4D7Core (binary)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem gap_start : ∀ u v s (c : Fin (radius false)),
    binary (bits stagegap0.old u v s) c.val=1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem gap_end : ∀ v (c : Fin 144),
    binary (bits endgap0 true v true) c.val=1 → c.val<63 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem reg_start : ∀ s (c : Fin (radius false)),
    binary (bits stagereg0.old false false s) c.val=1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem reg_end : ∀ s (c : Fin (radius false)),
    binary (bits endreg3 false false s) c.val=0 := by decide +kernel
variable {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem no_setup_four (b : Bridge false) (S : Setup false ι ν)
    (acceptedgap0 : stageCertified false stagegap0=true)
    (acceptedreg0 : stageCertified false stagereg0=true)
    (acceptedreg1 : stageCertified false stagereg1=true)
    (acceptedreg2 : stageCertified false stagereg2=true)
    (acceptedreg3 : stageCertified false stagereg3=true) : False := by
  have s0 := S.start_state _ gap_start
  have s1 := S.next_state _ _ (step_sound false stagegap0 endgap0 b acceptedgap0 coveredgap0) s0
  have low := high_excluded S endgap0 s1 gap_end
  have a0 := S.start_state_low _ low reg_start
  have a1 := S.next_state _ _ (step_sound false stagereg0 endreg0 b acceptedreg0 coveredreg0) a0
  have a2 := S.next_state _ _ (step_sound false stagereg1 endreg1 b acceptedreg1 coveredreg1) a1
  have a3 := S.next_state _ _ (step_sound false stagereg2 endreg2 b acceptedreg2 coveredreg2) a2
  have a4 := S.next_state _ _ (step_sound false stagereg3 endreg3 b acceptedreg3 coveredreg3) a3
  apply S.end_state_false endreg3 a4
  intro i k s c
  simpa only [low] using reg_end s c

end Sphere4SmallFinish
end

-- Sphere4SmallConclusion
section
namespace Sphere4Conclusion

open Sphere4SmallFinish Sphere4SmallSetupFinal Sphere4SmallWitness Sphere4SmallVerifiedBridge

theorem no_four_of_close (close : TableClose false) : ¬ Possible 4 := by
  intro p
  obtain ⟨X,⟨S⟩⟩ := setup_of_possible false p
  exact no_setup_four (bridge false close) S acceptedgap0 acceptedreg0 acceptedreg1 acceptedreg2 acceptedreg3

end Sphere4Conclusion
end

theorem OMA.solution : OMA.R_arxiv_2609_31689_R2.H1 := by
  intro X hn hu ha hb hc hd
  have hr : (X.card : ℝ) = 16 := by exact_mod_cast hn
  apply Sphere4Conclusion.no_four_of_close (Sphere4Conclusion.proved_table_close false)
  exact ⟨X, hn, Finset.card_pos.mp (by omega), hu, ha, by simpa only [hr,Nat.cast_ofNat] using hb, hc, by simpa only [hr,Nat.cast_ofNat] using hd⟩
