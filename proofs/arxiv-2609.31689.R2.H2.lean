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

end Setup
end Sphere4SmallPhase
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
def zWeightH2 (b packed : Nat) (i : Nat) : Int :=
  let t := (packed >>> (b * min i 15)) % (2^b)
  if t % 2 = 0 then (t / 2 : Nat) else -((t / 2 : Nat) : Int) - 1
def w0557 : Vec := zWeightH2 13 0x7e44000c0a02481817b80cf6052f7342a553000012419e553
def w0558 : Vec := zWeightH2 15 0x121583690cdb09ae0cd04f092e119b62784ddf12460da4135c9709246
def w0559 : Vec := zWeightH2 13 0x2c1c000db41de8f4d4e00db6da29c39e24040000ef41b6404
def w0560 : Vec := zWeightH2 14 0x32720f70ed70fe40003904c3f3b5ce416c50bf60f703f930fcbf6
def w0561 : Vec := zWeightH2 12 0x35500054a1d71e13d405754a3d4b732480001d7057248
def w0562 : Vec := zWeightH2 13 0x4f683605e10ab8000b4a4eb2f0969557c4840d8055c9d6484
def w0563 : Vec := zWeightH2 10 0x99001442248938013510e0b3cba0008904cba
def w0564 : Vec := zWeightH2 11 0x13903a17308a000b293b2e6595551120e81149d912
def w0565 : Vec := zWeightH2 9 0x12c00a222914e009511c2ce5e00114125e
def w0566 : Vec := zWeightH2 10 0x2720e8b908c002c49d2e4b1550880e82327488
def w0567 : Vec := zWeightH2 11 0x1e40026829254cc20254d0612c59e6000524129e6
def w0568 : Vec := zWeightH2 12 0x95010e2cf02f0002a925b2cf2a95381c210e02f25b1c2
def w0569 : Vec := zWeightH2 13 0x2a4000b5438f9d5cd400875aa1a83662ad80001c7c10ead8
def w0570 : Vec := zWeightH2 14 0x2d881658dc700a400033d4b93371ccf567807fc16580292e4c7fc
def w0571 : Vec := zWeightH2 11 0x116c0012c16c64d2f07c258979d191f0002d83e11f
def w0572 : Vec := zWeightH2 13 0x415800044914f8000bda12322497b534c5620000a7c246562
def w0573 : Vec := zWeightH2 9 0x454004a1718d302025261ce47000b84047
def w0574 : Vec := zWeightH2 11 0x10580011114e000bd8472225ed3515800029c23958
def w0575 : Vec := zWeightH2 6 0x3d0122938064a0ccf00a18f
def w0576 : Vec := zWeightH2 8 0xd800411d03471141478a40001d1140
def w0577 : Vec := zWeightH2 8 0x9700002c8b6e16006e6d31002c1631
def w0578 : Vec := zWeightH2 11 0x10800017f10a000ac87f2fe5657e10e0002143f90e
def w0579 : Vec := zWeightH2 8 0xba00ad1cd50e0aad0eb01a001c0a1a
def w0580 : Vec := zWeightH2 10 0x3e00019f1fc2856ca967d5bc98de0007f2a4de
def w0581 : Vec := zWeightH2 7 0x1700571dac404ae22c0c003820c
def w0582 : Vec := zWeightH2 9 0x7c000cf1f8515a5367ab72870000fca670
def w0583 : Vec := zWeightH2 7 0x10002900e400052012120000012
def w0584 : Vec := zWeightH2 6 0x3c0074fe7d51dff0e01354e
def w0585 : Vec := zWeightH2 11 0x256040005815c1a03902e07c160729b50703e0001ff
def w0586 : Vec := zWeightH2 10 0x831de2286513454001891dc494f16c000a214981
def w0587 : Vec := zWeightH2 10 0xa26300028118040682e048001b493148bc0651b
def w0588 : Vec := zWeightH2 8 0xdc9e36212128009d3d1d868c005224b5
def w0589 : Vec := zWeightH2 11 0xfd7840005c138178350280880e88496d0d05c002aab
def w0590 : Vec := zWeightH2 10 0x8e94a2005116c6c001872a44957954000e6189f3
def w0591 : Vec := zWeightH2 12 0xfcbc10000b61360ba0d404e0880722112db0d02e000d557
def w0592 : Vec := zWeightH2 11 0x8e8a58800a116a368003112a62455d2a6000730613e7
def w0593 : Vec := zWeightH2 12 0x12abb30000be11e0d60ee02609808821d2b70a82c601856f
def w0594 : Vec := zWeightH2 11 0x9208d85b0a71f2498102f12aa1a56e2aa0007984d43f
def w0595 : Vec := zWeightH2 14 0x148ae9f00002f611503740ef80740a7024a22d4a710920b20035161b
def w0596 : Vec := zWeightH2 13 0x95c21785802b321393a8150bff2bc867d754ae60001f704bd1b9
def w0597 : Vec := zWeightH2 15 0x1c21cb64000079e13f421d84c2008e0dcc1710b30984909c86d6819f3771
def w0598 : Vec := zWeightH2 14 0xbd312ca16186bf2fdcd9c0861d4d39543c577f1bae000148c15fae31
def w0599 : Vec := zWeightH2 13 0x41c415c00047e16d80588cc2d320c0a6147e47202c9348754b51
def w0600 : Vec := zWeightH2 12 0x166cc809e60513b00759b1f36374dbc7c362008000040184
def w0601 : Vec := zWeightH2 10 0x41a0b0009016c02230592085251c8e02c9a1d969
def w0602 : Vec := zWeightH2 9 0x1666028bf13801663d63a6f206c010001030
def w0603 : Vec := zWeightH2 11 0x41d0540012016a0188d0b520c2994791c02a4d0752d3
def w0604 : Vec := zWeightH2 10 0x16b320a18113c0159c7b63535c78d80080004062
def w0605 : Vec := zWeightH2 9 0x3f7fc0cb00085d3001591eafa02001d8ccf1
def w0606 : Vec := zWeightH2 9 0x1965820c1158114e4761a5f206a000000222
def w0607 : Vec := zWeightH2 8 0x32cb024600093c00483297020030285f
def w0608 : Vec := zWeightH2 8 0x14a2064d1102431b4d3ba02a0000000e
def w0609 : Vec := zWeightH2 8 0x30cb024a000344034a36970300302263
def w0610 : Vec := zWeightH2 8 0x169e044d1102411b4d3ba02801000008
def w0611 : Vec := zWeightH2 12 0x3b2ff50245ba0000435520615c2432be104d0003b02b07bb
def w0612 : Vec := zWeightH2 12 0x1a8c5605e61b16d0225252376234bfc923200190000110aa
def w0613 : Vec := zWeightH2 11 0x395ff4062fc000001730516048fafe84501e758a13fb
def w0614 : Vec := zWeightH2 11 0x1c57e0173151620094591f62e9a72717802203800022
def w0615 : Vec := zWeightH2 12 0x1c280d00630a0000002f604d31024860905301d1ce14c401
def w0616 : Vec := zWeightH2 11 0x1e17802530b12a0013e93961e987231620000c800809
def w0617 : Vec := zWeightH2 10 0x42182307c02c000c9132684a5c5022080042cde
def w0618 : Vec := zWeightH2 9 0xf47e1702705800677f4294e092e01a58e92d
def w0619 : Vec := zWeightH2 10 0xba001b08e11c001b1131f0565151622000424ac
def w0620 : Vec := zWeightH2 10 0x7da003700b000000ddb32844f4192206c9226125
def w0621 : Vec := zWeightH2 10 0x293ce241283ec00409ff3e0bca06864803c81cd8
def w0622 : Vec := zWeightH2 10 0xfdbfc70800000161a78b5548f83a361451250a45
def w0623 : Vec := zWeightH2 11 0x128e145a1f00001b0f51bd38c6724085041c851519ef
def w0624 : Vec := zWeightH2 12 0x8088083980000000420cb7452ad11b4284780b122229049b
def w0625 : Vec := zWeightH2 11 0xd0a4090dc084618c40f91b0610e094902012078955
def w0626 : Vec := zWeightH2 11 0x820fe8e800000009033bab2b623d0d23e0b2468a625d
def w0627 : Vec := zWeightH2 11 0x150740c0de0945e8c20f51b0600e194502c14076955
def w0628 : Vec := zWeightH2 11 0x830fd0eb00c00007037bab2c224d0924209e4b0a5269
def w0629 : Vec := zWeightH2 12 0x1885703a1be09e2d82f61eb1b42ec39b28903a0b21d52b5
def w0630 : Vec := zWeightH2 12 0x83a7ec3ba03600002e0ef7632d512f41448c0992702964dd
def w0631 : Vec := zWeightH2 11 0x210ac140e40b4570bb0f31bc5c0eb9430501a07295f
def w0632 : Vec := zWeightH2 11 0x858fc8f602800004040bbf2ee2850325008a540a727f
def w0633 : Vec := zWeightH2 12 0x268570521c40b42a62e01e51ba2d43b527f0520d41c52c3
def w0634 : Vec := zWeightH2 12 0x8727e83fc07200001810f7a930b14f4024b408b2bc2b0513
def w0635 : Vec := zWeightH2 11 0x310ac170e80bc538b80f31c45a8f193d05c1c86f967
def w0636 : Vec := zWeightH2 11 0x884f990204600001846bd731a2b4fe25c07e5c0ae29b
def w0637 : Vec := zWeightH2 13 0x39431419c3a40c31408b483c91c51618f564e506707b06d25b3
def w0638 : Vec := zWeightH2 13 0x88f3e4906416a00180004d2f673298b3cf6c98c0679860aa0a8f
def w0639 : Vec := zWeightH2 11 0x450cc1b0ec0c84f0b40f11cc580f893506c2086a973
def w0640 : Vec := zWeightH2 11 0x8b0f690e06a00a0004fbef3462f4f726e066660b02b7
def w0641 : Vec := zWeightH2 12 0x5086d07e1de0d82562c21e11d22b23f726307c11e1a12f5
def w0642 : Vec := zWeightH2 12 0x8ca79044c0f800f0001457f135f1853ce4ea0613582ca599
def w0643 : Vec := zWeightH2 13 0x5d439c22c3d20e01210af43c71d8154902e4b708c09b066660d
def w0644 : Vec := zWeightH2 13 0x8e83ca11c825201b800055304b37c8cb4ef0a1205e9bd0b70b63
def w0645 : Vec := zWeightH2 12 0x6c87d08e1f20de2442c41e91e22b041925308c140191319
def w0646 : Vec := zWeightH2 12 0x90876a48e14e0210001638413971ab3b251e04f3b22e45e9
def w0647 : Vec := zWeightH2 14 0x9d2a430d509c81378a3c354097525e0ce253acb550d2871e1de4fdf
def w0648 : Vec := zWeightH2 14 0xb7c260e5e6877203540001d36a8348b48a94711a8e052531a3991dc9
def w0649 : Vec := zWeightH2 14 0xb1aa790a80a080f98b7038889a92680da05364b030a606781dad023
def w0650 : Vec := zWeightH2 14 0xb8724685f0886c044c0001e56a5b4ad490145a9a84042541e3a51ec9
def w0651 : Vec := zWeightH2 14 0x1c72a910b90b5207b89383950a4d28d8cb45bb46650a208d60f6d431
def w0652 : Vec := zWeightH2 14 0xbbba44e634097c055c0001fe6bb94da49a94431b7603a551a3c81f93
def w0653 : Vec := zWeightH2 14 0x2fdab6f1298ce0051048834f0b2d29e8a1a673c19f0f70cf000818f7
def w0654 : Vec := zWeightH2 14 0xc02a43066c0a9e05bc0002136cd74eaca1d40f9c6001456663bf20c1
def w0655 : Vec := zWeightH2 13 0x2d5472440055c02305a0a7849f2220f515620140b916b01b8ae5
def w0656 : Vec := zWeightH2 13 0x9e83c496004ce04780086ff2f7403913cc3cbfc0002578c44d55
def w0657 : Vec := zWeightH2 12 0x3988fd1442f800002428e2892241a05b50bc0d836611262b
def w0658 : Vec := zWeightH2 12 0xa327945bc2b406d0221c79e74292432f26500004e43286e5
def w0659 : Vec := zWeightH2 12 0x3d492f15630200001028229522a1965cb0dc0ce392150673
def w0660 : Vec := zWeightH2 12 0xa627805d42fa09104c1c7a2543b24d2d068200050832c719
def w0661 : Vec := zWeightH2 12 0x44097516032a02b0002842b12281865f31300a63ba1be6df
def w0662 : Vec := zWeightH2 12 0xac07a661a35c0c307c1d1aad45d2692a26f000053e33e753
def w0663 : Vec := zWeightH2 13 0x4c34c9458c6da0818000a8c5db2160c0184a3540831f10888ea3
def w0664 : Vec := zWeightH2 13 0xb3a3de1994796102860074b69548194249c0ee40002c10d40f65
def w0665 : Vec := zWeightH2 12 0x5729df1763c00d70002ae33320417464523a0404222c67f5
def w0666 : Vec := zWeightH2 12 0xbb27c869a43c1491161cdbd549528f2347ea0005bc34e811
def w0667 : Vec := zWeightH2 11 0x6314d46d21610a000ac1cf1dc2b19f9560008f8de45d
def w0668 : Vec := zWeightH2 11 0xc1d011be25817627878e3f4b25747c438000be8dd421
def w0669 : Vec := zWeightH2 10 0x722af23936134112a111190426d4d80014a43a69
def w0670 : Vec := zWeightH2 10 0xce1fc7695c1e46c1e7574ecbb1a24e0019c39a3b
def w0671 : Vec := zWeightH2 10 0x9bb0b341aa20c27289750c0127b5520d5966c305
def w0672 : Vec := zWeightH2 10 0xdd2068018822c881d7a5514c513a84001b83c269
def w0673 : Vec := zWeightH2 10 0xc13693ba26384002d1d70140085dc823db493b8d
def w0674 : Vec := zWeightH2 10 0xe71de8b1c42548e217d756ce30c2a6001e646299
def w0675 : Vec := zWeightH2 9 0xdf6f5414c40800811d1889e131036bc2f1f3
def w0676 : Vec := zWeightH2 9 0xd52a200dc239186bc14b99c0138003a11145
def w0677 : Vec := zWeightH2 10 0xa3a31471f829c000e1cf1cc65575982157a852c9
def w0678 : Vec := zWeightH2 10 0x908865794a17c5c0ee592e4890eda20014a329d3
def w0679 : Vec := zWeightH2 11 0xbecce5cf47c18a0001fd2731661535bae0ef0720e63f
def w0680 : Vec := zWeightH2 11 0xc4c9260646610a0003ddb135e6d516bda0171c9d263f
def w0681 : Vec := zWeightH2 16 0xc35065dd65de9708317113380000a71532472b834d3184302055714e8a10c34f
def w0682 : Vec := zWeightH2 16 0xc35054517268951026db106a0a69afa5375933854627832213eb7db87feac34f
def w0683 : Vec := zWeightH2 11 0xc80c1da24b63263c8005832e25453ec4e18eed9ee63f
def w0684 : Vec := zWeightH2 11 0xc80965f74ca21a2d033df33466c52fc4206b131c263f
def w0685 : Vec := zWeightH2 11 0xc80a0dcc4a629a4780cdeb2925754dc5e0530618263f
def w0686 : Vec := zWeightH2 11 0xc80885f34ae22a40829e1f2fe6652dc520011498063f
def w0687 : Vec := zWeightH2 13 0x9c41e5d5a4df822690800192a91da8fb4fb2dbe033b209135387
def w0688 : Vec := zWeightH2 13 0x9c419ed748e281e690a012b3512279244e4ada800034490e9385
def w0689 : Vec := zWeightH2 11 0xc80a8d8144638a6701a5c122a43d2cc7c0d2ea16663f
def w0690 : Vec := zWeightH2 11 0xc8089db54542ea64001e1528a52512c6a056fc15563f
def w0691 : Vec := zWeightH2 14 0xc3514f95361f483f64d6e0a2aba91f2474f43ee3ba10adb1a56d30d3
def w0692 : Vec := zWeightH2 14 0xc3511575e69f76370cd1e03c2de524a48e53cee34809cdd12531b0d3
def w0693 : Vec := zWeightH2 13 0x9c42434da4be03d9981830909d1638974ca2eac143a781209387
def w0694 : Vec := zWeightH2 13 0x9c41e2cfd8bf037097a01d918b1b18c5cb2ee8e0e6aa710f1387
def w0695 : Vec := zWeightH2 14 0xc3517cd38c9c00565cf8e11fa7a1192c5393b3e57e1f056f05ca30d3
def w0696 : Vec := zWeightH2 14 0xc35139943b1b8c4d84ed40b629cf1f5c70b326e540166d910569b0d3
def w0697 : Vec := zWeightH2 13 0x9c427dc8e8a824d8995041ceff125878cafef6e1d1a1f92fd387
def w0698 : Vec := zWeightH2 13 0x9c4227ca90a6648898c82f0fa91718a3494ef5e188a45122d387
def w0699 : Vec := zWeightH2 11 0xc80d0c8d3186b27f05a48d156244cdd0e292a398d63f
def w0700 : Vec := zWeightH2 11 0xc80b2caa30465e7c0434bf1ae2eca6d0c232b117f63f
def w0701 : Vec := zWeightH2 14 0xc351b0d173974c7334fa6185218b11b43db314e8702ebd25666330d3
def w0702 : Vec := zWeightH2 14 0xc3517511f2166e6c94f22126a32717f457d271684c285d3de61430d3
def w0703 : Vec := zWeightH2 11 0xc80e7c322c27f2778633f3102204bcd523468c1b563f
def w0704 : Vec := zWeightH2 11 0xc80c8c542987727004642116a2dc8fd482d29a9a363f
def w0705 : Vec := zWeightH2 13 0x9c4305c0387f86a29500488b130b286c48cb0fe2d599496d5387
def w0706 : Vec := zWeightH2 13 0x9c42b541507da67995883c4bad0ed885c7130fa2a79ad9639387
def w0707 : Vec := zWeightH2 13 0x9c42e6400073e6959320480b090a9874480f11c2c6994969d387
def w0708 : Vec := zWeightH2 13 0x9c42dac0007646ad93e03c0af10da88f46e71202ee98a1769387
def w0709 : Vec := zWeightH2 13 0x96030440006ac62f91c0490a7b08887147b70102779a81515387
def w0710 : Vec := zWeightH2 13 0x98c2bf400066c66391c83a4ab70cb88fc5cb0a42979a495f5387
def w0711 : Vec := zWeightH2 13 0x8ee34ac0006585b792f847c9d700005fc892eb62049be9301387
def w0712 : Vec := zWeightH2 13 0x92330ec00061c5ed93e8318a01000083c76ef741e49c712e1387
def w0713 : Vec := zWeightH2 20 0x6eabe61d2f0f3522803431859268de154c44c2650e1e2004b7278a54bb98000004309e2090c8ab7f
def w0714 : Vec := zWeightH2 20 0x8222655df9087f429d724b57b3490c000004e8931362a14f9320ec96c19e00000403fa24ec48f39d
def w0715 : Vec := zWeightH2 11 0x57142c001be266248cb14528c3e98196c0f2638c53e1
def w0716 : Vec := zWeightH2 10 0x7a03507cbc735e64ccf93215300238000361895b
def w0717 : Vec := zWeightH2 11 0x40934c001c8182140bc0b3308409a08da0c24f8b4313
def w0718 : Vec := zWeightH2 9 0xd01cc62cad6fc246bd7e4bc67e800060a929
def w0719 : Vec := zWeightH2 8 0x68f7005c25104c234e34a52c1340489d
def w0720 : Vec := zWeightH2 7 0xa85c4a8ab91ca564ec4e2001083b
def w0721 : Vec := zWeightH2 13 0x36f4e1c1d6a562729d681f407368302921fa4b800007a07b0861
def w0722 : Vec := zWeightH2 13 0x3834e1c20ea9a2a5a0301340776bf018a22e50a00006f87c4859
def w0723 : Vec := zWeightH2 11 0x4218fc1db682de9482f01d86c10ac795e0002389928b
def w0724 : Vec := zWeightH2 11 0x4258fc1eb7e3069e01e01589009ac896c0002109c283
def w0725 : Vec := zWeightH2 11 0x4298fc21b5c2ee8f02800f8880c2d19740001f09927b
def w0726 : Vec := zWeightH2 11 0x4258fc25b7a31a9b01b0078c4072d697e0001b89b26f
def w0727 : Vec := zWeightH2 11 0x43d8fc22b522f68a02400f88c08ad49860001e09927b
def w0728 : Vec := zWeightH2 11 0x4398fc23b7231a9681800b8cc04adc98e0001a89a26d
def w0729 : Vec := zWeightH2 13 0x3a84e1c2869c62a199780ec0026d000623325ba0000638844815
def w0730 : Vec := zWeightH2 13 0x3794e1c21ea762909ca00c4017702004a3f655e00005007d07af
def w0731 : Vec := zWeightH2 11 0x4ed8fc38b0c38a7f00d0008d8002d29fc010238ad2ab
def w0732 : Vec := zWeightH2 11 0x4cd8fc36b363928e00500092c016df9f200c1d0ac28f
def w0733 : Vec := zWeightH2 11 0x5618fc45adc3da7f00000093801ecfa3e0442b8b12d7
def w0734 : Vec := zWeightH2 11 0x5398fc37b0a3b29080001f958026d6a1c0602a89f2cf
def w0735 : Vec := zWeightH2 13 0x4754e1c32a87c3039a0800008575300262a67420830b6879c9af
def w0736 : Vec := zWeightH2 13 0x4464e1c28e9222e39cf00000c1766002631a6ce07e0a6872095f
def w0737 : Vec := zWeightH2 13 0x4b44e1c34a7fa3129a800460b777200022167960ac0d60770a47
def w0738 : Vec := zWeightH2 13 0x4a34e1c30289631a9dd005a0f57ac00022d277e0b40cc06f8a1f
def w0739 : Vec := zWeightH2 11 0x6558fc51a5e42a8181781d9b003eb0a9c0dc470ac35b
def w0740 : Vec := zWeightH2 11 0x63d8fc3fa723da958178499cc02ea9a6e10448096363
def w0741 : Vec := zWeightH2 13 0x53f4e1c4d269e379981024a0007b4024e0ee8de0ba0e80920ad7
def w0742 : Vec := zWeightH2 13 0x5424e1c49a6fc3809b6827603b7eb01fe12e8ce0c10e788f8ae1
def w0743 : Vec := zWeightH2 13 0x5524e1c4e667838197c826a0007b902560da9000c50f30928b03
def w0744 : Vec := zWeightH2 13 0x5464e1c4d66f638e9a682aa0007fe02361828f80c30e88948acd
def w0745 : Vec := zWeightH2 13 0x5814e1c53264a39f985828600080101ce11695e0ef10e8934b67
def w0746 : Vec := zWeightH2 13 0x5794e1c52a69a3b19a4030e00081d02ce1569680e60fd092cb33
def w0747 : Vec := zWeightH2 11 0x7658fc6a9be48e7b843800a3c0b687b0c1405d0ca3d1
def w0748 : Vec := zWeightH2 11 0x7558fc679ca48685050800a4c10682b00130578ca3c1
def w0749 : Vec := zWeightH2 13 0x6554e1c5e24a63db98a84560008500295f06a8210513e8b28cbf
def w0750 : Vec := zWeightH2 13 0x6364e1c5be5043d69ab04aa00086e0355f42a5210f1328ab4c83
def w0751 : Vec := zWeightH2 14 0x7eab0d31d74ba04d24f6815b4000a64019f9b1da481460c7037c9fe1
def w0752 : Vec := zWeightH2 14 0x7c3b0d31cbcc884cc50ac174c000a8982179c4d9d01528bfa3579f49
def w0753 : Vec := zWeightH2 16 0x9faac34f23b718e2595f40de24ef0000bb18093593cb83fe14c63b104f0294e7
def w0754 : Vec := zWeightH2 16 0x9e50c34f215d158e53e5458828fd0000b8be0b5d8b937dcc12b4383e50c093cb
def w0755 : Vec := zWeightH2 13 0x91a4e1ca4e0ae5718fb8cd229e9c40addd0706601d1239918e6d
def w0756 : Vec := zWeightH2 13 0x8dd4e1ca8e10657690a0d4230a9c40bb5d0b0220021079958ddd
def w0757 : Vec := zWeightH2 11 0xba98fcd28386f6509068d6c8037652d400245da0249d
def w0758 : Vec := zWeightH2 11 0xb598fcd78546fe5510f8fac803be52d2a00454a0746f
def w0759 : Vec := zWeightH2 11 0xc818fca18675a267911884c8027df1ce00006922f515
def w0760 : Vec := zWeightH2 11 0xc3d8fca485159e6d919896c802d5eecc800064a284fb
def w0761 : Vec := zWeightH2 13 0x9c445dc4ea2a533799b8b6600095d02dd2aad6803317399cd08d
def w0762 : Vec := zWeightH2 13 0x9c444bc50226b3409cb0b62000991020d25ed5e04017999c9097
def w0763 : Vec := zWeightH2 11 0xc8165c648d941e838e9800bfc0e57dc4a0407721054b
def w0764 : Vec := zWeightH2 11 0xc815fc668c542a930e8800c400a577c460507921054f
def w0765 : Vec := zWeightH2 13 0x44e1c31e0000bb000009a4b0140811c5d070f06b8ef8798837
def w0766 : Vec := zWeightH2 13 0x3ce1c37e3b51c2000011251c000029c90c8550eb84a8a8c773
def w0767 : Vec := zWeightH2 14 0x30d30ad43031c6800003fca6a0c0c0ff1a793470ad471a29a9347
def w0768 : Vec := zWeightH2 14 0x30d3109c47f1a100000724cc011fc1c92a513e9109c68433013e9
def w0769 : Vec := zWeightH2 11 0x98fc2881d1940001194e1420846626b09a470a528b
def w0770 : Vec := zWeightH2 11 0x98fc4083b15c0001e9981c60eca627b0f6458cb2a5
def w0771 : Vec := zWeightH2 13 0x4e1c1be11d18e00000e23f008e81c44ac7d306f8c707e07d3
def w0772 : Vec := zWeightH2 13 0x4e1c2da1b117500001864d80d8830c7c48170b68ba89b0817
def w0773 : Vec := zWeightH2 15 0x5f869c1d7873b22c4000011892e206ee08ac58927fb07963c0097326ef
def w0774 : Vec := zWeightH2 15 0x7b869c3338aa9217000001e697540baa0f1c95e29770d0236d0ba72829
def w0775 : Vec := zWeightH2 13 0x4e1c14a1071af00000ee3aa08381dc4207ef0528d787547ef
def w0776 : Vec := zWeightH2 13 0x4e1c25219719b000018e48a0cb831c72483b0948cd891483b
def w0777 : Vec := zWeightH2 13 0x44e1c1160c11a200000d637c09b81ac3fc7eb0448e406fc80d
def w0778 : Vec := zWeightH2 13 0x5ce1c2061d91c5000018e45c09f83146dc8630818ca88ac835
def w0779 : Vec := zWeightH2 14 0x30d3044c25723b80000454878095c1151251423044c8ee21e1423
def w0780 : Vec := zWeightH2 14 0x30d3095c3c12220000078ca900f041e321294d9095c8882a414d9
def w0781 : Vec := zWeightH2 11 0x38fc0b8552700001190807608c4629d02e49883293
def w0782 : Vec := zWeightH2 11 0x78fc1e8872600001d94a0ca0ec822b707a470a42ad
def w0783 : Vec := zWeightH2 15 0x1869c085843325dc00000fc8f8e086607e43fc28df02164bb87c728df
def w0784 : Vec := zWeightH2 15 0x1869c1bb86f5246800001c793980dea0e3c7a12a5706ee48d09cc2a57
def w0785 : Vec := zWeightH2 17 0x48e1a7c0272126527f20000010423a8e06e38202c3ae4a59b0094933d0743ca3f3
def w0786 : Vec := zWeightH2 17 0x5be1a7c14e21dd92712000001c5e4a7e0be38385c7424ac1f051a929c09384aa19
def w0787 : Vec := zWeightH2 11 0x18fc0003b28c0080d8e807606c382a7000518742a7
def w0788 : Vec := zWeightH2 11 0x18fc1186727c0001a9280ce0d4722c10464f8942c1
def w0789 : Vec := zWeightH2 13 0x4e1c0000b31fa014805a29805980b42ac85b0000fd053085b
def w0790 : Vec := zWeightH2 13 0x3ce1c086159210000015636808e82ac5488b90208fe86c08a3
def w0791 : Vec := zWeightH2 15 0x1869c0000351275c07c00508c9806a2028432829dd00004eb864c29dd
def w0792 : Vec := zWeightH2 15 0x1869c05285ef2a6800001b8906e0bde0dc462c2bcd014a54d08372bcd
def w0793 : Vec := zWeightH2 11 0x18fc000312880c8000c4062000312b3000510622b3
def w0794 : Vec := zWeightH2 11 0x18fc0005b2c4000198fc0b60cc612d30005887e2d3
def w0795 : Vec := zWeightH2 13 0x4e1c0000931fb028800c25e04980182308730000fd84bc873
def w0796 : Vec := zWeightH2 13 0x4e1c000113226004811e302089823c4908d700011306048d7
def w0797 : Vec := zWeightH2 14 0x30d3000015b274024a01b8554056c06e0ab154300009d01551543
def w0798 : Vec := zWeightH2 14 0x30d300002872ad012603346d40a1c0cd168165f0000ab41b5165f
def w0799 : Vec := zWeightH2 13 0x4e1c0000791f803f008c21803c81181f488d0000fc043088d
def w0800 : Vec := zWeightH2 13 0x4e1c0000f7222020008a2ae07b81144508f5000111055c8f5
def w0801 : Vec := zWeightH2 11 0x18fc000232801a011098046088272c10005004c2c1
def w0802 : Vec := zWeightH2 11 0x18fc0004b2c40e8068d4096034552e30005886a2e3
def w0803 : Vec := zWeightH2 11 0x18fc0001f2881d81509403e0a8232c50005104a2c5
def w0804 : Vec := zWeightH2 11 0x18fc000472bc150000be08e000532e70005785f2e7
def w0805 : Vec := zWeightH2 12 0x8290000001840d607407a00007400638700018407a387
def w0806 : Vec := zWeightH2 13 0x44fc0000c31e50398000210061800039080f0000f2842080f
def w0807 : Vec := zWeightH2 10 0x3cb000222708c1800a0886012d890009c02989
def w0808 : Vec := zWeightH2 9 0x4e42a452b0005668228ad60bf0a958d0bf
def w0809 : Vec := zWeightH2 12 0x9b70000601981560f402a0600f40d53f500019802a3f5
def w0810 : Vec := zWeightH2 10 0x28509ca7330001b4de29c6d689ab09ccc379ab
def w0811 : Vec := zWeightH2 12 0x95100006a18e11c0d404a06a0d40fd3bd00018e04a3bd
def w0812 : Vec := zWeightH2 10 0x225000a1388231fcc22847f6118b000e23098b
def w0813 : Vec := zWeightH2 10 0x3c50002a29070148220a8521a583000a408983
def w0814 : Vec := zWeightH2 8 0xc3003f54072f463f2f9a9300544693
def w0815 : Vec := zWeightH2 12 0x96300007019e1040c60640700c61193c300019e0643c3
def w0816 : Vec := zWeightH2 9 0x73c009d6702ce6a64e9cefd69003394d69
def w0817 : Vec := zWeightH2 14 0x25ab00001e41a803d80c681dc079031a12c4f2700006a00770f27
def w0818 : Vec := zWeightH2 11 0x1a7c0026561c06cdaa644ca6d6f3565000c3932565
def w0819 : Vec := zWeightH2 12 0x94d00007e1a80de0bc08807e0bc13d3b90001a80883b9
def w0820 : Vec := zWeightH2 9 0x64c009760000d6944b9aeed51003012951
def w0821 : Vec := zWeightH2 13 0x495400010a1a606102c8130085059054674f0000d3026074f
def w0822 : Vec := zWeightH2 10 0x3130012b5f000345224acd1b8a990017c48a99
def w0823 : Vec := zWeightH2 16 0xb24900000b0220580c920d1a0d300b020d1a1bf14697000020580d304697
def w0824 : Vec := zWeightH2 13 0x7254000b7171b0100f96aaa5b89f2f91d91f00038d955591f
def w0825 : Vec := zWeightH2 16 0xb17d00000bd021180ab60cd80f3c0bd00cd81da94673000021180f3c4673
def w0826 : Vec := zWeightH2 13 0x6d84000b737040340f5aa4a5b99eb78bd89d000382149589d
def w0827 : Vec := zWeightH2 18 0x2e2150000043b42468807f20b9e0602a10ed02e782b8ad197f0000091a2180a9197f
def w0828 : Vec := zWeightH2 16 0x7daf00003711435a082822e52eec371122e58a1e76bd0000435a2eec76bd
def w0829 : Vec := zWeightH2 14 0x39ef000059e2e380000e68814167839a394d6010000b8e2051601
def w0830 : Vec := zWeightH2 12 0x9e700046b5640e42bd3a646b2bdb009710005643a6971
def w0831 : Vec := zWeightH2 12 0xea100017c2f80170f422817c0f43ad59b0002f822859b
def w0832 : Vec := zWeightH2 10 0x28700115578342b4f0454adada610015e3c261
def w0833 : Vec := zWeightH2 13 0x74d40003142fe01c43d048818a07a0f12b3300017f0910b33
def w0834 : Vec := zWeightH2 11 0x15440021f5a0190a89f443e546ab4e5000b40fa4e5
def w0835 : Vec := zWeightH2 14 0x3a6b000062a2fe80e30f3891218a83ce3c556690000bfa2449669
def w0836 : Vec := zWeightH2 12 0xaa300043f5a00ca2a53e843f2a5aae9cb0005a03e89cb
def w0837 : Vec := zWeightH2 12 0xd0b0001a82c408d0ec2621a80ec3f54ed0002c42624ed
def w0838 : Vec := zWeightH2 10 0x2e7000ff5f0182951c3fca5a428f0017c4728f
def w0839 : Vec := zWeightH2 13 0x68640003522c404643ac4c21a90758fd69d900016209849d9
def w0840 : Vec := zWeightH2 11 0x1734001fd5f40b8a4a363fa5269051f000be91b51f
def w0841 : Vec := zWeightH2 14 0x343100006a42c402350eb09841a903ac3f553b50000b1026113b5
def w0842 : Vec := zWeightH2 12 0xb9b0003fb5f205c29346c3fb293a42a410005f246ca41
def w0843 : Vec := zWeightH2 10 0x2c30006a2c03d0d0b41a8343ad17000b02d117
def w0844 : Vec := zWeightH2 9 0x4a400253d00026601284ce0d1001e8c0d1
def w0845 : Vec := zWeightH2 11 0x1ba400108370264411c221020926abb0006e0e12bb
def w0846 : Vec := zWeightH2 10 0x2e90005b4c8010bcf016c2f4620b001323c20b
def w0847 : Vec := zWeightH2 12 0xbcf0002142b00eb14c2ae21414c4414970002b02ae497
def w0848 : Vec := zWeightH2 11 0x1b140009554c058099ee12a04d174b7000a98f74b7
def w0849 : Vec := zWeightH2 10 0x25b0006a2282f1088a1a842364eb0008a228eb
def w0850 : Vec := zWeightH2 9 0x564001d4401006620e80ce0f100220c4f1
def w0851 : Vec := zWeightH2 10 0x3e1000e03103d250c43809476553000c431153
def w0852 : Vec := zWeightH2 10 0x225000633e82404c9e18c13509c7000fa279c7
def w0853 : Vec := zWeightH2 11 0x1f14001c03141f4941883804a1d9aa5000628c42a5
def w0854 : Vec := zWeightH2 11 0x1124000c53e81181293c18a095423910007d09e391
def w0855 : Vec := zWeightH2 11 0x19ac001a2250104941183444a1bba070004a08c207
def w0856 : Vec := zWeightH2 10 0x191001014d06614c9240453b5a3d0013424a3d
def w0857 : Vec := zWeightH2 13 0x60cc00066c21a02bc95c3d633612b9b2a77d00010d07ac77d
def w0858 : Vec := zWeightH2 12 0x2fd0004633ce1062151e8463215b8e6e90003ce1e86e9
def w0859 : Vec := zWeightH2 12 0xd6500035a25e03b2921da35a29269945700025e1da457
def w0860 : Vec := zWeightH2 11 0x3e8002a528408ccc8b654a6672b2310005085b231
def w0861 : Vec := zWeightH2 12 0xe0f00034828407725e22234825e69947d00028422247d
def w0862 : Vec := zWeightH2 11 0x368002ab2a8054c48b4556627362550005505a255
def w0863 : Vec := zWeightH2 12 0xe2500034828a08325a22a34825a69748300028a22a483
def w0864 : Vec := zWeightH2 11 0x340002a52a8024c38b054a61f3225900055058259
def w0865 : Vec := zWeightH2 10 0x3bb000ce2b835218a0338866952b000ae2812b
def w0866 : Vec := zWeightH2 9 0xc000a72b000ba2a53977309b00158549b
def w0867 : Vec := zWeightH2 11 0x1fb4001782e42b4641842f03219ba5d0005c8c225d
def w0868 : Vec := zWeightH2 10 0x5a001532d8082cc5254cb3d1149000b614949
def w0869 : Vec := zWeightH2 10 0x3f7000bc2e855190c22f06466d2d000ba3092d
def w0870 : Vec := zWeightH2 9 0xb000a92e010b2285496744a30017050a3
def w0871 : Vec := zWeightH2 9 0x70c082c290e4006a16001167302148d473
def w0872 : Vec := zWeightH2 7 0xc01b2c70e8a367722f005852f
def w0873 : Vec := zWeightH2 14 0x70d300000002090000000077c171c0001e2953116d44f037211a3
def w0874 : Vec := zWeightH2 14 0x170d30d9490126100000000b28000010b30695ed162c0f239191cd
def w0875 : Vec := zWeightH2 11 0x18fc2b8591bc000009560b20047527f0ae378ab27f
def w0876 : Vec := zWeightH2 11 0x18fc4588d1800000e9a211a074b928f116300d128f
def w0877 : Vec := zWeightH2 13 0x14e1c1f209d150000001641c0ba800055c7cb07d8c888307f9
def w0878 : Vec := zWeightH2 13 0x1ce1c33a2a518f00000a64fc05881b489c8470cc87b8a0c7dd
def w0879 : Vec := zWeightH2 21 0x4c4b3c1cc860f877173da0000000184e3f03607c3b80309c4eb9c7bc0d073218b9ed07e06c7bc0d
def w0880 : Vec := zWeightH2 21 0x4c4b3c300ea1946b14a400000000c7c24cf7a0ca35818f8480e207ee4d0c03a8a520099ef47ee4d
def w0881 : Vec := zWeightH2 13 0x24e1c1b20a717500000003f809780004c87ed06c8ce87f0809
def w0882 : Vec := zWeightH2 13 0x24e1c2da11113700000a24ca0ff81148108190b88bf899084b
def w0883 : Vec := zWeightH2 13 0x4e1c1820df19500000003d806f80004848070608ca87b0807
def w0884 : Vec := zWeightH2 13 0x4e1c2ba17b16900000a24b60bd81447b483d0ae8b4896c83d
def w0885 : Vec := zWeightH2 11 0x18fc1c8392040000013609a000572910724389a295
def w0886 : Vec := zWeightH2 11 0x58fc328591bc0000897611203c9a2a30ce3f0bb2af
def w0887 : Vec := zWeightH2 11 0x18fc1783d2280000212c07a0105129b05e4509629b
def w0888 : Vec := zWeightH2 11 0x18fc3086d1ec000099700da04c922ab0c23d8b82ab
def w0889 : Vec := zWeightH2 13 0x1ce1c1220df1be000002439a04580383c08330478d2873481f
def w0890 : Vec := zWeightH2 13 0x1ce1c23a17b195000004a45808880ac6f487508d8ba08b485d
def w0891 : Vec := zWeightH2 12 0xec50000002b802806e1ee00006e0125fb0002b81ee5fb
def w0892 : Vec := zWeightH2 12 0x8090fb1171040000612961170612f23bd0fb1042963bd
def w0893 : Vec := zWeightH2 18 0x2a5650000029a018da055541666812920a680599a1310d03e500000636804a4903e5
def w0894 : Vec := zWeightH2 18 0x4a699dd15e946cc316cd0000008f0ce170168ec24a1435b1416315ae45060381993cdb
def w0895 : Vec := zWeightH2 14 0x36e10000de60d4925242c07f137990b06b7d04700003521fc5047
def w0896 : Vec := zWeightH2 14 0x7e8e9231cabb1a9000012853fe291c49d7bb1ad9228c66a4f09a9f
def w0897 : Vec := zWeightH2 10 0x2bf000b40b0e03405f2d0d0574cd0002c17ccd
def w0898 : Vec := zWeightH2 10 0x2111d481138000dd0620437619551d44e41955
def w0899 : Vec := zWeightH2 12 0xb070002e00b438834e1712e034e58d33f0000b417133f
def w0900 : Vec := zWeightH2 11 0x1e640020364c694ebb5c40675eb75a7000c99ae5a7
def w0901 : Vec := zWeightH2 11 0x160c001700b4710d40b92e06a16399f0001685c99f
def w0902 : Vec := zWeightH2 10 0x3cb00101650d33adae404ebadad3001946bad3
def w0903 : Vec := zWeightH2 10 0x2c3000be0c0ca328492f8ca5d4cb00030124cb
def w0904 : Vec := zWeightH2 9 0x704007761174d6ca3b9ae995b00309955b
def w0905 : Vec := zWeightH2 9 0x46c004c0a148a41d261492a51000503a51
def w0906 : Vec := zWeightH2 8 0xb3002f4e2529502f29868b004e508b
def w0907 : Vec := zWeightH2 9 0x43c00540c0e89c072a139464b000600e4b
def w0908 : Vec := zWeightH2 8 0xbd0025541d1f52251f749300545293
def w0909 : Vec := zWeightH2 8 0xff0054201e4c0c544ca54900200c49
def w0910 : Vec := zWeightH2 7 0x14c00434814a608a5d3f006933f
def w0911 : Vec := zWeightH2 10 0x27d000d01384c2f01c340bc66cb70004e070b7
def w0912 : Vec := zWeightH2 8 0xcf00084250695e0869929f00425e9f
def w0913 : Vec := zWeightH2 14 0x30d30001da408fdbd6125800c76904969ca483b000023f003083b
def w0914 : Vec := zWeightH2 14 0x30d30001e900b5dda80e000007a403809d2c7e500002d700007e5
def w0915 : Vec := zWeightH2 11 0x18fc023dc076db8500207b82828f90d0080ec1010d
def w0916 : Vec := zWeightH2 11 0x18fc003f20aaea03a0187e41d28e8fd0001540c0fd
def w0917 : Vec := zWeightH2 13 0x4e1c014c1005baae83e406460807ca00a34900502dc0c8349
def w0918 : Vec := zWeightH2 13 0x4e1c000c52087adb02d804a62905b1ffe317000043c094317
def w0919 : Vec := zWeightH2 11 0x18fc0040202ab38540a48042a2be8f9000054520f9
def w0920 : Vec := zWeightH2 11 0x18fc00420056c304509a84022ac18ed0000ac4d0ed
def w0921 : Vec := zWeightH2 11 0x18fc00404036ad8500a4808282c78ed00006c520ed
def w0922 : Vec := zWeightH2 11 0x18fc00424056bb8440a6848222cb8e50000ac530e5
def w0923 : Vec := zWeightH2 11 0x18fc0041004aab85109c82028ad48e10000944e0e1
def w0924 : Vec := zWeightH2 11 0x18fc0043006ab98450a086022ad98d70000d4500d7
def w0925 : Vec := zWeightH2 13 0x4e1c000cc4042a1984341ca662086a3c62af00002143942af
def w0926 : Vec := zWeightH2 13 0x4e1c000d2205aa42038c1d2691071a3fa29100002d43a4291
def w0927 : Vec := zWeightH2 11 0x18fc0041e066a885508e83c2aae88cf0000cc470cf
def w0928 : Vec := zWeightH2 11 0x18fc00444086b804b08e88825af18c300010c470c3
def w0929 : Vec := zWeightH2 11 0x18fc0042a076a505508a8542aaf68c10000ec450c1
def w0930 : Vec := zWeightH2 11 0x18fc0044208ab404c088884262f68bf000114440bf
def w0931 : Vec := zWeightH2 13 0x4e1c000d060619fb843c19e683087a56624d000030c33c24d
def w0932 : Vec := zWeightH2 13 0x4e1c000d58078a1e83881aa6ac071259222b00003c435422b
def w0933 : Vec := zWeightH2 11 0x18fc0043a08e9f8580808742c30e8af00011c400af
def w0934 : Vec := zWeightH2 11 0x18fc004540aeaa8490848a824b118a300015c420a3
def w0935 : Vec := zWeightH2 11 0x18fc0043408e998560808682b3108a900011c400a9
def w0936 : Vec := zWeightH2 11 0x18fc004520aea684a0808a42531789d00015c4009d
def w0937 : Vec := zWeightH2 11 0x18fc0044209a9785807a8842c31f89f0001343d09f
def w0938 : Vec := zWeightH2 11 0x18fc004560b2a304b07c8ac25b1f8970001643e097
def w0939 : Vec := zWeightH2 13 0x4e1c000d300769c48434188698086a70e1e300003b43101e3
def w0940 : Vec := zWeightH2 13 0x4e1c000d6a0899e583841926b5070a70e1c9000044c3241c9
def w0941 : Vec := zWeightH2 14 0x30d300020b008fd0c814583fa82c0516c34c491000023f0fe8491
def w0942 : Vec := zWeightH2 14 0x30d300021460a6524a11883f28518462c34c46500002990fc8465
def w0943 : Vec := zWeightH2 11 0x18fc0042808e828520888502931f88f00011c4408f
def w0944 : Vec := zWeightH2 11 0x18fc0043a0a28f0460868742331f88b0001444308b
def w0945 : Vec := zWeightH2 13 0x4e1c000ce606998403ec1bc67307e270e1b7000034c3781b5
def w0946 : Vec := zWeightH2 13 0x4e1c000d1e07b9ab03681b268f06d270e1a700003dc3681a7
def w0947 : Vec := zWeightH2 11 0x18fc00416086700480a282c2431f87d00010c5107d
def w0948 : Vec := zWeightH2 11 0x18fc0042809a7c03d09e8501eb1f8770001344f077
def w0949 : Vec := zWeightH2 11 0x18fc0040a0866483f0b28182031f86f00010c5a06d
def w0950 : Vec := zWeightH2 11 0x18fc0041c09a700350b28381ab1f86b00013459069
def w0951 : Vec := zWeightH2 14 0x30d30001f3407ccb2e0e705d87cd039cc28c33100001f31760331
def w0952 : Vec := zWeightH2 14 0x30d30001fe20944cc00c605ae7f88318c34c30b000025116b830b
def w0953 : Vec := zWeightH2 11 0x18fc003e20724d82f0d87c417b1085d0000e46c05d
def w0954 : Vec := zWeightH2 11 0x18fc0040c0925f02e0c68181731f85900012463059
def w0955 : Vec := zWeightH2 11 0x18fc003d20664602c0e27a41630985d0000cc7105d
def w0956 : Vec := zWeightH2 11 0x18fc003e2076530250dc7c412b0885d0000ec6e05d
def w0957 : Vec := zWeightH2 11 0x18fc0039e042388200fa73c102ea8630000847d063
def w0958 : Vec := zWeightH2 11 0x18fc003b405e430160f87680b2ef8590000bc7c059
def w0959 : Vec := zWeightH2 11 0x18fc0037a02a2f0191086f40cad586700005484067
def w0960 : Vec := zWeightH2 11 0x18fc003ae05a3e0160fc75c0b2ee8570000b47e057
def w0961 : Vec := zWeightH2 11 0x18fc003320001b80912a66404aab86d0000009506d
def w0962 : Vec := zWeightH2 11 0x18fc0036602a2a00611e6cc032c585d0000548f05d
def w0963 : Vec := zWeightH2 11 0x18fc00b260001400413864c022a78670020009c067
def w0964 : Vec := zWeightH2 11 0x18fc0033e00e2280012a67c002ab86900001c95069
def w0965 : Vec := zWeightH2 13 0x4e1c0229b400002b00003f64da00020fe13500880007ec135
def w0966 : Vec := zWeightH2 13 0x4e1c0009de00005d00223bc4ef00460ba1570000000778157
def w0967 : Vec := zWeightH2 13 0x4e1c0009a600902280003ec4d300020f213700000487d8137
def w0968 : Vec := zWeightH2 13 0x4e1c0009ca00104c804a3d44e500960ae14700000087a8147
def w0969 : Vec := zWeightH2 13 0x4e1c00093e01d014003240649f0065fd215b00000e880c15b
def w0970 : Vec := zWeightH2 13 0x4e1c00097a00f03f00763ea4bd00edfda15d00000787d415d
def w0971 : Vec := zWeightH2 14 0x30d300013fe0740024037ca824ff80df8c2c4e100001d02a084e1
def w0972 : Vec := zWeightH2 14 0x30d300016120388196046ca3e584811b95fc3f900000e228f83f9
def w0973 : Vec := zWeightH2 15 0x1869c000256a0954000010a953a4ad408561118b13000012a8a9d0b13
def w0974 : Vec := zWeightH2 15 0x1869c000264a08600b8818294f04c940c160e78b1d000010c0a780b1d
def w0975 : Vec := zWeightH2 15 0x23869c009249e0a10000010f9518496407fe07c8b97002c1430a920b6f
def w0976 : Vec := zWeightH2 15 0x1869c000257408f008501ac95464ae80d660568b4f000011e0aa30b4f
def w0977 : Vec := zWeightH2 15 0x1869c021200a0e300000153953e40140a9dcce8e2300841c60a9f0e23
def w0978 : Vec := zWeightH2 15 0x1869c000200e0d5806f021d95ca401c10edc128e3300001ab0ae50e33
def w0979 : Vec := zWeightH2 14 0xaf0d3018066c1ef00000b8cb0a1a6829735eccbf013079a2cd0c47
def w0980 : Vec := zWeightH2 14 0x30d300005d01e180c40f0cbb817403c32ebccbf00007862ee0cbf
def w0981 : Vec := zWeightH2 13 0x8ce1c04c29218c000024e46a1520424ac651900f0c288f84e9
def w0982 : Vec := zWeightH2 13 0x4e1c00025218101383024b012906049565190000c08960519
def w0983 : Vec := zWeightH2 13 0x3e3cafe70f38890cce1e7113889c425a9aa24fd9c3bae67104fd
def w0984 : Vec := zWeightH2 13 0x446c4be70f3888e1ce1e7113889c421a1aa24fd9c3b8367104fd
def w0985 : Vec := zWeightH2 11 0x12c71fe407c32cdbd640c80deb1f945c7ef8720145
def w0986 : Vec := zWeightH2 11 0x10c71fe4076f2cda8640c80d431f945c7eedf20145
def w0987 : Vec := zWeightH2 11 0x5c12ff1fe4069f334f1640c815fb1f963c7f21720163
def w0988 : Vec := zWeightH2 11 0x6290ff1fe40637334cb640c815db1f963c7f19720163
def w0989 : Vec := zWeightH2 13 0x3ba670f2ce5d4b63d60d3889672c1a70e4699c3aea6710469
def w0990 : Vec := zWeightH2 13 0x356670f3265c8b8fd5dd3889932bba70e4699c3ae46710469
def w0991 : Vec := zWeightH2 13 0x3b2670f2985e3b4fd63138894c2c6270e4579c3af1e710457
def w0992 : Vec := zWeightH2 13 0x34ee70f2ee5d6b7ad6013889772c0270e4579c3aeb6710457
def w0993 : Vec := zWeightH2 11 0x13071fd906b6dcd95640b20cab1f969c7ed6f20169
def w0994 : Vec := zWeightH2 11 0x110f1fda869ee8d8f640b50c7b1f969c7ed3f20169
def w0995 : Vec := zWeightH2 18 0x2e419f423f1a806e6c589a566a9bd090c6a019aa6f423cdaaff423db9b1f4240daaf
def w0996 : Vec := zWeightH2 18 0x2963df423f26e06c00da23d6447bd090c9b81911ef423cdad7f423db003f4240dad7
def w0997 : Vec := zWeightH2 11 0x12df1fcc84fa7ad2564099092b1f963c7e9f720163
def w0998 : Vec := zWeightH2 11 0x10df1fcda4d28351b6409b48db1f963c7e9a720163
def w0999 : Vec := zWeightH2 13 0x3b6e70ee483819284ced38872419da70e46b9c39c0e71046b
def w1000 : Vec := zWeightH2 13 0x353670ee7a360940cc6938873d18d270e46d9c39b0671046d
def w1001 : Vec := zWeightH2 13 0x4e2270ee161124ce495138870b12a270e5a19c388927105a1
def w1002 : Vec := zWeightH2 13 0x4e2270ee421044b7c8e538872111ca70e5979c38822710597
def w1003 : Vec := zWeightH2 13 0xb1ce1c9a6e5f4634e1d0d7388644a1b6710b552dca332710b55
def w1004 : Vec := zWeightH2 13 0x4e1cbbad23415492503f388691a07e710b4b2eea0aa710b4b
def w1005 : Vec := zWeightH2 13 0x4e1ca6ed8d4e74e1d0433886c6a086710c5d29ba73a710c5d
def w1006 : Vec := zWeightH2 13 0x4e1c9f2d6f4f64e1d1173886b7a22e710c5727ca7b2710c57
def w1007 : Vec := zWeightH2 11 0x18fcd5c556498fd4ce408aaa67203f3356c93203f3
def w1008 : Vec := zWeightH2 11 0x18fccbc4b6598fd5de40896aef203f332ecb3203f3
def w1009 : Vec := zWeightH2 11 0x190269cd5c8178427e409aa13f2063f9a79032063f
def w1010 : Vec := zWeightH2 11 0x190265cc7c8172c34e4098e1a72063f9979032063f
def w1011 : Vec := zWeightH2 11 0x1b9031fe37c812f408640c42083205bbc7f903205a5
def w1012 : Vec := zWeightH2 11 0x139031fe1fc8121c05e40c1a003205bdc7f903205ad
def w1013 : Vec := zWeightH2 13 0x4e2270f2979c427ac6850b094b8d0a7113879c3ce22161387
def w1014 : Vec := zWeightH2 13 0x4e2270f2599c4259c5910c892c8b227113879c3ce22191387
def w1015 : Vec := zWeightH2 13 0x29ce2270f2ed9c4277c6590e492c8ce27113879c3ce220e5387
def w1016 : Vec := zWeightH2 13 0x29ce2270f2af9c4256c5610fc90e8afa7113879c3ce22115387
def w1017 : Vec := zWeightH2 14 0x30d4c34eeb1c3518871f129a4bac47c4c3530d3c34f0d4a6930d3
def w1018 : Vec := zWeightH2 14 0x30d4c34ee19c35173b1a4a9e0b864692c3530d3c34f0d4a7830d3
def w1019 : Vec := zWeightH2 11 0x2f9031fe11c80c747a564bce3e32063fc7f902a263f
def w1020 : Vec := zWeightH2 11 0x2f9031fdfdc80bcc6656cba63432063fc7f902a663f
def w1021 : Vec := zWeightH2 13 0x4e2270f2bd9c4269c5c10aa95e8b827113879c3ce22155387
def w1022 : Vec := zWeightH2 13 0x4e2270f2819c424944d10c094089a27113879c3ce22181387
def w1023 : Vec := zWeightH2 11 0x2b9031fe13c80c3c6f564bda38b2063fc7f902a463f
def w1024 : Vec := zWeightH2 11 0x279031fdffc80b945c56cbb62f32063fc7f902a863f
def w1025 : Vec := zWeightH2 13 0x4e2270f2c99c425d452d0b49648a5a7113879c3ce22169387
def w1026 : Vec := zWeightH2 13 0x4e2270f28d9c423d443d0cc946887a7113879c3ce22199387
def w1027 : Vec := zWeightH2 11 0x239031fe13c80bf462568be63232063fc7f902a763f
def w1028 : Vec := zWeightH2 11 0x239031fe01c80b544f570bc228b2063fc7f902ab63f
def w1029 : Vec := zWeightH2 13 0x4e2270f2d19c424ec4790c696888f27113879c3ce2218d387
def w1030 : Vec := zWeightH2 13 0x4e2270f2979c4230c38d0e094b871a7113879c3ce221c1387
def w1031 : Vec := zWeightH2 13 0x19ce2270f3019c424744090f6953883a7113879c3ce22161387
def w1032 : Vec := zWeightH2 13 0x19ce2270f2c99c4229c325110937866a7113879c3ce22195387
def w1033 : Vec := zWeightH2 13 0x4e2270f2d79c423f43a90e296b87527113879c3ce221c5387
def w1034 : Vec := zWeightH2 13 0x4e2270f29f9c4221c2c50fc94f858a7113879c3ce221f9387
def w1035 : Vec := zWeightH2 13 0x17ce2270f2ff9c4235c33111295886827113879c3ce221a5387
def w1036 : Vec := zWeightH2 13 0x17ce2270f2c99c4219424d12e93c84ba7113879c3ce221d9387
def w1037 : Vec := zWeightH2 11 0x19031fe07c80b1c38572c0e1c32063fc7f902b963f
def w1038 : Vec := zWeightH2 11 0x19031fdf7c80a8c2757abee13b2063fc7f902bd63f
def w1039 : Vec := zWeightH2 15 0x1bb86a30d3defdc350aa1c2cd5606bb2a170b0d461a7c34f86a2a6f61a7
def w1040 : Vec := zWeightH2 15 0x1bf86a30d3ddf7c350a1a41b9568cb9160e6b0d461a7c34f86a2ab061a7
def w1041 : Vec := zWeightH2 11 0x19031fe07c80a9c2457ec0e1232063fc7f902bf63f
def w1042 : Vec := zWeightH2 11 0x19031fdf7c80a1413586bee09b2063fc7f902c363f
def w1043 : Vec := zWeightH2 11 0xb9031fde1ba140c36640baa1cb2063fc7f75b2063f
def w1044 : Vec := zWeightH2 11 0xb9031fdcdb9934c29640b821632063fc7f74b2063f
def w1045 : Vec := zWeightH2 11 0x19031fd59a28f54b1576ab258b2063fc7f452bb63f
def w1046 : Vec := zWeightH2 11 0x19031fd49a24ebca157ca9250b2063fc7f44abe63f
def w1047 : Vec := zWeightH2 11 0x19031fd51a1cefca9576aa254b2063fc7f43abb63f
def w1048 : Vec := zWeightH2 11 0x19031fd41a18e649a57ca824d32063fc7f432be63f
def w1049 : Vec := zWeightH2 11 0x19031fd47a14eb4a1578a8e50b2063fc7f42abc63f
def w1050 : Vec := zWeightH2 11 0x19031fd37a10e1c9257ea6e4932063fc7f422bf63f
def w1051 : Vec := zWeightH2 11 0x19031fd1b9f4f7c9e57aa364f32063fc7f3eabd63f
def w1052 : Vec := zWeightH2 11 0x19031fd0b9f0eec8f580a1647b2063fc7f3e2c063f
def w1053 : Vec := zWeightH2 11 0x19031fc919a93b4a558692252b2063fc7f352c363f
def w1054 : Vec := zWeightH2 11 0x19031fc819a532c9758a9024bb2063fc7f34ac563f
def w1055 : Vec := zWeightH2 11 0x19031fc8199537ca05869025032063fc7f32ac363f
def w1056 : Vec := zWeightH2 11 0x19031fc719912f49258a8e24932063fc7f322c563f
def w1057 : Vec := zWeightH2 13 0x4e1d05a4f80000520770ad827c0ee0b7a6cb41680015b06cb
def w1058 : Vec := zWeightH2 13 0x4e1d0d2466000049064cb542330c9895a6ed43480016a86ed
def w1059 : Vec := zWeightH2 13 0x4e1d09e55600005287fcb042ab0ff8c2e6d542780016086d5
def w1060 : Vec := zWeightH2 13 0x4e1d1124c400004986d8b7e2620db0a0e6f544480016fc6f5
def w1061 : Vec := zWeightH2 13 0x71ce1df66f4e00003d926d24c7fd24c270e9337ca80023248ab
def w1062 : Vec := zWeightH2 13 0xfce1e0e2fd000003392092fc7f4240a70e94383680025c4931
def w1063 : Vec := zWeightH2 11 0x938fe82ce6000139795daa3cbc31faf19f6002d02c5
def w1064 : Vec := zWeightH2 11 0x138fea1d1000010971614a30b8b1faf7a82003052f1
def w1065 : Vec := zWeightH2 13 0x4e2270ed3f72d137c6d914e69f8db27113879c3b96a29d387
def w1066 : Vec := zWeightH2 13 0x4e2270ed1172711f46611566888cc27113879c3b93a2ad387
def w1067 : Vec := zWeightH2 11 0x19031fc2792c5cc8c59884e4632063fc7f25acc63f
def w1068 : Vec := zWeightH2 11 0x19031fc199245548259a8324132063fc7f24acd63f
def w1069 : Vec := zWeightH2 11 0x19031fc1392855c8b5a682645b2063fc7f252d363f
def w1070 : Vec := zWeightH2 11 0x19031fc059204e4835a880a41b2063fc7f242d463f
def w1071 : Vec := zWeightH2 11 0xe531fc0383457c6b64080635b2063fc7f06b2063f
def w1072 : Vec := zWeightH2 11 0xe8b1fbf5834504636407ea31b2063fc7f06b2063f
def w1073 : Vec := zWeightH2 13 0x4e1e70ed4f29c04ac0e73886a781ce7113879c394e2711387
def w1074 : Vec := zWeightH2 13 0x4e1e70ed27295032c15338869382a67113879c394aa711387
def w1075 : Vec := zWeightH2 13 0x4e1de9ecfa00007b0f2938867d1e5232e77f7a7800271077f
def w1076 : Vec := zWeightH2 13 0x4e1de2ebea0000710d993885f51b31fae78d78b800271078d
def w1077 : Vec := zWeightH2 11 0x18fe72c28000279366408509b2cfa659ca00320265
def w1078 : Vec := zWeightH2 11 0x18fe69bd0000241166407a08b288a699a600320269
def w1079 : Vec := zWeightH2 14 0xa0870d4c34f0d447870d39eaace4c350000c34cba9c34c0009608891
def w1080 : Vec := zWeightH2 14 0x94ff0d4c34f0d4424f0d39572d1cc350000c34cbb9c34c0009a588fd
def w1081 : Vec := zWeightH2 11 0x8779031fe4043b8feb2544c800031f959c7e15e9e151
def w1082 : Vec := zWeightH2 11 0x7ff9031fe403ef8fe8b55ac800031f963c7e12ea915d
def w1083 : Vec := zWeightH2 16 0x8c65c350c34fc3504909c34fc35099b0c35012b4c34f2f0fc34f0e2b99aa2f1b
def w1084 : Vec := zWeightH2 16 0x94a1c350c34fc350477fc34fc3509c96c3500858c34f306bc34f092f9c923077
def w1085 : Vec := zWeightH2 11 0x19031fe4073f8fe92406c81492468fbc7ee7e030fb
def w1086 : Vec := zWeightH2 11 0x19031fe407338fe87414c8143a3c905c7ee660a105
def w1087 : Vec := zWeightH2 11 0x19031fe407578fe93418c8149a618e9c7eeae0c0e9
def w1088 : Vec := zWeightH2 11 0x19031fe4074b8fe87424c8143a568f1c7ee96120f1
def w1089 : Vec := zWeightH2 13 0x4e2270f38848fce1db98e349c437323ce2cd9c3a47dc682cd
def w1090 : Vec := zWeightH2 13 0x4e2270f388488ce1db00e5e9c436023462e79c3a445cbc2e7
def w1091 : Vec := zWeightH2 13 0x4e2270f262216ce1d5e10089312bc270e4ef9c390b60104ef
def w1092 : Vec := zWeightH2 13 0x4e2270f288212ce1d54d0309442a9a70e4f99c390960604f9
def w1093 : Vec := zWeightH2 11 0x1eb9031fd1e0e38fd805c0b109731f9f1c7e086be1d5
def w1094 : Vec := zWeightH2 11 0x1eb9031fd2a0df8fd735ceb289131f9f5c7e076c51d9
def w1095 : Vec := zWeightH2 11 0x19031fce20e18fd075fe9c483b1fa0dc7e1c2ff20d
def w1096 : Vec := zWeightH2 11 0x19031fcee0e98fcfa60c9dc7d31fa13c7e1d306213
def w1097 : Vec := zWeightH2 13 0x28ce2270ee1a19c4e1ca61388732142270e7199c38e0a710735
def w1098 : Vec := zWeightH2 13 0x4e2270ee721c94d2c9fd38873913fa70e77f9c38e4a71077f
def w1099 : Vec := zWeightH2 11 0x13071fb3e2224c07164067c38b1f967c7e44720167
def w1100 : Vec := zWeightH2 11 0x11071fb441e6498626406883131f967c7e3cf20167
def w1101 : Vec := zWeightH2 13 0x3c0670ea281af8f185b53885140b6a70e4799c38d7e710479
def w1102 : Vec := zWeightH2 13 0x35de70ea3a17e8ea04f938851d09f270e47d9c38bf671047d
def w1103 : Vec := zWeightH2 11 0x13471fb422324e0786406843c31f96fc7e4672016f
def w1104 : Vec := zWeightH2 11 0x114f1fb461f24b86964068c34b1f971c7e3e720171
def w1105 : Vec := zWeightH2 11 0x137f1fb442364f87c6406883e31f977c7e46f20177
def w1106 : Vec := zWeightH2 11 0x11871fb481fa4d06d64069036b1f977c7e3f720177
def w1107 : Vec := zWeightH2 11 0x13b71fb4623e5108064068c4031f97dc7e47f2017d
def w1108 : Vec := zWeightH2 11 0x11bf1fb4c1fe4f07164069838b1f97fc7e3ff2017f
def w1109 : Vec := zWeightH2 14 0x2733c34d9a8235ca2e207b0d466a081ec34cc01c34c8d7c350c01
def w1110 : Vec := zWeightH2 14 0x2367c34d9d41f7c9ee1ccb0d46750732c34cc13c34c7dfc350c13
def w1111 : Vec := zWeightH2 11 0x145f1fb4c24a5588964069844b1f991c7e49720191
def w1112 : Vec := zWeightH2 11 0x126f1fb5220a5387a6406a43d31f993c7e41720193
def w1113 : Vec := zWeightH2 11 0x14a71fb4e2565708d64069c46b1f997c7e4af20197
def w1114 : Vec := zWeightH2 11 0x12b71fb542125587e6406a83f31f999c7e42720199
def w1115 : Vec := zWeightH2 11 0x14c71fb502665808f6406a047b1f995c7e4cf20195
def w1116 : Vec := zWeightH2 11 0x12df1fb562265607f6406ac3fb1f999c7e44f20199
def w1117 : Vec := zWeightH2 11 0x14cf1fb5027e5808f6406a047b1f98fc7e4ff2018f
def w1118 : Vec := zWeightH2 11 0x12ef1fb5623e560806406ac4031f993c7e47f20193
def w1119 : Vec := zWeightH2 11 0x14c71fb5229a5788e6406a44731f985c7e53720185
def w1120 : Vec := zWeightH2 11 0x12e71fb5825a5587f6406b03fb1f989c7e4b720189
def w1121 : Vec := zWeightH2 11 0x14b71fb522be5688d6406a446b1f977c7e57f20177
def w1122 : Vec := zWeightH2 11 0x12d71fb5827a5507e6406b03f31f97bc7e4f72017b
def w1123 : Vec := zWeightH2 11 0x16469eb1c0a20002c6406381631f9c1a7a147201c1
def w1124 : Vec := zWeightH2 11 0x145ea0b220660001e6406440f31f9c3a820cf201c3
def w1125 : Vec := zWeightH2 11 0x16669db1c0b20002b64063815b1f9bda76167201bd
def w1126 : Vec := zWeightH2 11 0x14869fb240760001e6406480f31f9c1a7e0ef201c1
def w1127 : Vec := zWeightH2 11 0x173671b0c0001b40c6406180631f9db9c6003201db
def w1128 : Vec := zWeightH2 11 0x152680b1a00012c086406340431f9d5a02003201d5
def w1129 : Vec := zWeightH2 11 0x17be5eb08048254006406100031f9eb97a093201eb
def w1130 : Vec := zWeightH2 11 0x159673b1802818c006406300031f9df9ce053201df
def w1131 : Vec := zWeightH2 11 0x18fe28af413845424e405e81271fa1d8a22732021d
def w1132 : Vec := zWeightH2 11 0x18fdcaad434c80c75e405a83af1fa8172a69b20281
def w1133 : Vec := zWeightH2 13 0x4e1db9e9540b40bcc15f3884aa02be70e66d6e785a271066d
def w1134 : Vec := zWeightH2 13 0x4e1d78690023315c44e338848009c670e7a35e1919a7107a3
def w1135 : Vec := zWeightH2 15 0x1869c8919fe6ba4d69c52eae1a83fcc97570d3c7352247749b0d44735
def w1136 : Vec := zWeightH2 15 0x1869c6c6a018c351749550be1a84030a85f0d3c8cf1b1b86a30d448cf
def w1137 : Vec := zWeightH2 11 0x18fd928de710cbc5de401bc2ed9ac5d64ae232045d
def w1138 : Vec := zWeightH2 11 0x18fd9f8dc6a4b9461e401b830d80c4d67ed4b2044d
def w1139 : Vec := zWeightH2 11 0x18fe008005388cc00640000000a5c73802a7320473
def w1140 : Vec := zWeightH2 11 0x18fe1580049474c0064000000089c5585692b20455
def w1141 : Vec := zWeightH2 11 0x18fd918471202242346608e1180b2cf646242332cf
def w1142 : Vec := zWeightH2 11 0x18fdd284f15c204244ea09e1201432174a2ba75321
def w1143 : Vec := zWeightH2 13 0x4e1d3362ff00101842f0c6817f85e09988174cd80098d0817
def w1144 : Vec := zWeightH2 13 0x4e1cfb22d10fb05dc070be416880e08c88bf3ec87d97c88bf
def w1145 : Vec := zWeightH2 11 0x18fd898f500007c3c3f81ea1e0c4297626001fc297
def w1146 : Vec := zWeightH2 11 0x18fd418e71401dc093ce1ce048b42cb506281e72cb
def w1147 : Vec := zWeightH2 14 0x30d3335e137782184d079df9e84dc1e7c352aab335de087e7aaab
def w1148 : Vec := zWeightH2 14 0x30d330be0b77a697a50cadf8482dc32bc352ae130bde9a7e12ae1
def w1149 : Vec := zWeightH2 13 0x4e1cac6d395eb24340c2c7669c81867111292b1af598ed129
def w1150 : Vec := zWeightH2 13 0x4e1ca42d05607230c1c6c6a682838e71113f290b0398d513f
def w1151 : Vec := zWeightH2 13 0x4e1caead2b5ee21a400ac2269580167111612baaf71845161
def w1152 : Vec := zWeightH2 13 0x4e1c8c2d0d68b229419abb468683367111e9230b4597691e9
def w1153 : Vec := zWeightH2 13 0x1ce1c42ed7f80a273c16ea1a6be82ce711387100c091415387
def w1154 : Vec := zWeightH2 13 0x1ce1c3fed4180c256c252a1c69f84967113870f3c0a9415387
def w1155 : Vec := zWeightH2 16 0xc34f18f5859d9c4657b701b16266859d01b1c350c34f18f59c466266c34f
def w1156 : Vec := zWeightH2 16 0xc34f17f3832b9c745303062b6264832b062bc350c34f17f39c746264c34f
def w1157 : Vec := zWeightH2 11 0x38fc78c3d9b49fc0d31887606b2063f1d33818963f
def w1158 : Vec := zWeightH2 11 0x38fc74c279b896405b1884e0272063f1c33818963f
def w1159 : Vec := zWeightH2 11 0x18fc85c339788e41f3048660fb2063f2172f18263f
def w1160 : Vec := zWeightH2 11 0x18fc80c1f97c8440c30483e0632063f2032f98263f
def w1161 : Vec := zWeightH2 11 0x18fec6c816102a4646409023232063fb1ac232063f
def w1162 : Vec := zWeightH2 11 0x18fec1c6d6181fc516408da28b2063fb06c332063f
def w1163 : Vec := zWeightH2 13 0x4e1e2bee254c1084c4d138871289a27113878afa60a711387
def w1164 : Vec := zWeightH2 13 0x4e1e28ade54c506543d93886f287b27113878a2a62a711387
def w1165 : Vec := zWeightH2 11 0x18fec7c8b61c2b45f6409162fb2063fb1ec3b2063f
def w1166 : Vec := zWeightH2 11 0x18fec2c776242144c6408ee2632063fb0ac4b2063f
def w1167 : Vec := zWeightH2 15 0x1869dd7bc4bd7494272c49c491c897a24e30d461a775eee92a48e61a7
def w1168 : Vec := zWeightH2 15 0x1869dcb8c36175a41ca4361483686c21b0b0d461a772e2eb4a41b61a7
def w1169 : Vec := zWeightH2 11 0x18fdc3c395202143a45a8721d32052f70ea422d52f
def w1170 : Vec := zWeightH2 11 0x18fdcac1f4b016c2546a83e12b2050372a96235503
def w1171 : Vec := zWeightH2 11 0x18fdb5c334dc2043543c8661ab205096d69ba1e509
def w1172 : Vec := zWeightH2 11 0x18fdbdc1f4a815c2145083e10b204f76f6952284f7
def w1173 : Vec := zWeightH2 11 0xc8175f1fe3fc8091cfc640c80a550d9b15b64ef2063f
def w1174 : Vec := zWeightH2 11 0xc817271fe3fc80894ef640c80a85039b55c64e72063f
def w1175 : Vec := zWeightH2 11 0xc817871fe3fc80b44ff640c80a0d179cb4fa3ff2063f
def w1176 : Vec := zWeightH2 11 0xc817471fe3fc80a9cee640c80a2d0e9d15163ef2063f
def w1177 : Vec := zWeightH2 11 0xc818ff1fe3fc814f59f640c80ca4f69e51924cf2063f
def w1178 : Vec := zWeightH2 11 0xc818ff1fe3fc81555a8640c80d34e59e914e51f2063f
def w1179 : Vec := zWeightH2 13 0x9c44e1e70f3879c44e1db1d3889c41ab475e8bd18aa0967112a3
def w1180 : Vec := zWeightH2 13 0x9c44e1e70f3879c44e1db053889c41be46b28d916da0d67112af
def w1181 : Vec := zWeightH2 11 0xc818ff1fe3fc818fe3b640c8067491b092a6baf205e3
def w1182 : Vec := zWeightH2 11 0xc818ff1fe3fc818fe3b640c806dc83b11286bd7205e5
def w1183 : Vec := zWeightH2 13 0x9c44e1e70f3879c44e1db153889c40e2c6f6a01284a4be711271
def w1184 : Vec := zWeightH2 13 0x9c44e1e70f3879c44e1db153889c40f74642a1726aa53e71127f
def w1185 : Vec := zWeightH2 11 0xc818ff1fe3fc818fdb5640c801c048c05456a5720625
def w1186 : Vec := zWeightH2 11 0xc818ff1fe3fc818fdb4640c801583ac0d432a7720629
def w1187 : Vec := zWeightH2 15 0xc350b8f30d3e1a7c351869f0d42858c3502d78f3540a394726de70d461a7
def w1188 : Vec := zWeightH2 15 0xc350c56b0d3e1a7c351869f0d42846c350247102a3fff94fe70670d461a7
def w1189 : Vec := zWeightH2 13 0x9c42c4270f3879c44e1e7106309c40a746688df5c18516711387
def w1190 : Vec := zWeightH2 13 0x9c42fda70f3879c44e1e7106029c40bf47408cf5be84ee711387
def w1191 : Vec := zWeightH2 13 0x9c42aea70f3879c44e1e7106269c407dc5a491d5dc8386711387
def w1192 : Vec := zWeightH2 13 0x9c42e8a70f3879c44e1e7105f89c4095c68090b5d9835e711387
def w1193 : Vec := zWeightH2 13 0x8800dce70e77e8f934f483f3889c39624b891bb1ccce22711387
def w1194 : Vec := zWeightH2 13 0x8840d1e70e7a68f233c48c73889c3974cbdd1b71c7ce22711387
def w1195 : Vec := zWeightH2 11 0x8d0b371f9868f8cb463e40c7e4fd875a13cf56b2063f
def w1196 : Vec := zWeightH2 11 0x8d4af71f98e8f8c546ee40c7e55d8f5a13cb5632063f
def w1197 : Vec := zWeightH2 11 0x6ad1271f8146d48d41ee40c7e2d65d5b157316b2063f
def w1198 : Vec := zWeightH2 11 0x6b50d71f81e6d88842ae40c7e336645b156b1732063f
def w1199 : Vec := zWeightH2 11 0x6751a71f8006c489413e40c7e2a6645b759f11b2063f
def w1200 : Vec := zWeightH2 11 0x6711771f8006bc8241de40c7e2fe725b75a31032063f
def w1201 : Vec := zWeightH2 11 0x5214c71f91158469c11640c7e15ef65bb696ed32063f
def w1202 : Vec := zWeightH2 11 0x53d43f1f8f759c66403640c7e1d6f55b967af032063f
def w1203 : Vec := zWeightH2 11 0x4815c6fb9875a877c04640c7e1bf205c3676f132063f
def w1204 : Vec := zWeightH2 11 0x4ad5370b9635806a400640c7e1e7205bd68aee32063f
def w1205 : Vec := zWeightH2 17 0x4124565b6bd966b0b62e82399c14bf86a0c34f8a4d70d416d4d5ed5be7eb0d41869f
def w1206 : Vec := zWeightH2 17 0x4297547d6bd0e64f3645322994228f86a0c34f8c3bf0d416d815d7ebf1330d41869f
def w1207 : Vec := zWeightH2 11 0x27c8631fa8d9e4e4c1be40c7e2772061384766b2063f
def w1208 : Vec := zWeightH2 11 0x2a87c31fa699ccdbc26e40c7e2e72060f8236432063f
def w1209 : Vec := zWeightH2 11 0x1d59031fafdc3105407dbec7e1e72063f9d79032063f
def w1210 : Vec := zWeightH2 11 0x1f59031faddc30fe414dbec7e25f2063f9bf9032063f
def w1211 : Vec := zWeightH2 11 0x18d9031fb2bc39094035b6c7e18f2063fa179032063f
def w1212 : Vec := zWeightH2 11 0x1cd9031fb01c20fc407d98c7e1bf2063f9f79032063f
def w1213 : Vec := zWeightH2 11 0x1099031fb6dc7d18c085eac7e1df2063fa6b9032063f
def w1214 : Vec := zWeightH2 11 0x12d9031fb49c7d0fc04de4c7e2572063fa4f9032063f
def w1215 : Vec := zWeightH2 13 0x1f4ce2270eb8f99c1a6c700ede9c38c0e7113879c3ce22711387
def w1216 : Vec := zWeightH2 13 0x1f9ce2270eb0f99316446b8e789c38dee7113879c3ce22711387
def w1217 : Vec := zWeightH2 11 0x27f9031fbb1c4c874904c2c7e3df2063fc7f9032063f
def w1218 : Vec := zWeightH2 11 0x2879031fb89c4071c8a4a0c7e4772063fc7f9032063f
def w1219 : Vec := zWeightH2 11 0xc599031fa919558fc5c518c7efc32063fb1ec6b2063f
def w1220 : Vec := zWeightH2 11 0xc819031fa7b9598e442524c7ef1b2063faeaca32063f
def w1221 : Vec := zWeightH2 11 0xc819031fa7f95d8fc50518c7ef932063fb0ac632063f
def w1222 : Vec := zWeightH2 11 0xc819031fa6d96589c3a520c7eec32063fae2cab2063f
def w1223 : Vec := zWeightH2 11 0xc819031fa7796d8fc4051ec7ef1b2063faf2c932063f
def w1224 : Vec := zWeightH2 11 0xc819031fa5997181437516c7ee6b2063fae2ca32063f
def w1225 : Vec := zWeightH2 13 0x9c44e2270e77d7644cb42d8fe89c3ae0271138788aa742711387
def w1226 : Vec := zWeightH2 13 0x9c44e2270e71d7674a0425cfd49c3abea71138787da782711387
def w1227 : Vec := zWeightH2 13 0x9c44e2270e72f76d4acc2b8fc89c3acea71138788aa72a711387
def w1228 : Vec := zWeightH2 13 0x9c44e2270e6cd76f4804250fb09c3aae2711387880a75a711387
def w1229 : Vec := zWeightH2 14 0xc3530d4c34d14f953adc30c52736c34db50c3530d3aa8d87cc3530d3
def w1230 : Vec := zWeightH2 14 0xc3530d4c34d05f9562c090a6a6fcc34da12c3530d3a9c5896c3530d3
def w1231 : Vec := zWeightH2 11 0xc819031fa1f9996dc2e4fcc7ed9b2063fae6c8b2063f
def w1232 : Vec := zWeightH2 11 0xc819031fa0199d5fc274f6c7ecfb2063fad6c9b2063f
def w1233 : Vec := zWeightH2 14 0xc3530d4c34cfab96aab290b9268cc34d9e8c3530d3aa65860c3530d3
def w1234 : Vec := zWeightH2 14 0xc3530d4c34cedf96ca9b1092a668c34d8a6c3530d3a96d884c3530d3
def w1235 : Vec := zWeightH2 13 0x9c44e2270e5eb79242e4248f4a9c3a852711387882a6f2711387
def w1236 : Vec := zWeightH2 13 0x9c44e2270e58d794402c1fcf349c3a672711387879a712711387
def w1237 : Vec := zWeightH2 11 0xc819031f9c99bd4bc2d4dcc7ec8b2063fadec732063f
def w1238 : Vec := zWeightH2 11 0xc819031f9af9c13fc254d6c7ebeb2063facec832063f
def w1239 : Vec := zWeightH2 13 0x9c44e2270e5377a73e94238f109c3a602711387879a6e2711387
def w1240 : Vec := zWeightH2 13 0x9c44e2270e4dd7a83bf41fcefe9c3a43a711387870a6fa711387
def w1241 : Vec := zWeightH2 11 0xc819031f9719f9344284b8c7ebeb2063fad6c6b2063f
def w1242 : Vec := zWeightH2 11 0xc819031f9539fd26c244b2c7eb5b2063facec732063f
def w1243 : Vec := zWeightH2 13 0x9c44e2270e62e9a61c4c8f48d49c3a479e99387911a6ba711387
def w1244 : Vec := zWeightH2 13 0x9c44e2270e62e99e1b1c83c8ec9c3a329f2d387906a6aa711387
def w1245 : Vec := zWeightH2 13 0x9c44e2270e3f697924d44e89e49c3a6823093878fba592711387
def w1246 : Vec := zWeightH2 13 0x9c44e2270e3f697123ac4349fc9c3a53a39d3878f0a582711387
def w1247 : Vec := zWeightH2 11 0xc819031f88abe8f040338ec7ecab2063fb46bdb2063f
def w1248 : Vec := zWeightH2 11 0xc819031f886be8f3c1cb9ec7ebe32063fb1ec1b2063f
def w1249 : Vec := zWeightH2 11 0xc819031f825b8d18481b64bc6ca32063fc26a732063f
def w1250 : Vec := zWeightH2 11 0xc819031f811b8911c8ab70ba6c632063fc12a832063f
def w1251 : Vec := zWeightH2 13 0x9c44e2270e1598d23b9c93eb24851acba7113879c39dd2711387
def w1252 : Vec := zWeightH2 13 0x9c44e2270e1218cf3a549b6b48836abfa7113879b29dfa711387
def w1253 : Vec := zWeightH2 11 0xc818ff1fe407c02f88638e889902a4e3fc7e08f2063f
def w1254 : Vec := zWeightH2 11 0xc818ff1fe407a43b87a39882d90288e3fc7e07f2063f
def w1255 : Vec := zWeightH2 13 0x9c44e1e70e9e99c44e2021eb949c40d7270eb05735ce1e71037a
def w1256 : Vec := zWeightH2 13 0x9c44e1e70e9659c44e202b2baa9c40d9a70eb3d73fce1e71036c
def w1257 : Vec := zWeightH2 11 0xc818ff1fb2bc819002bbb4c804531fb8593b8ff2011c
def w1258 : Vec := zWeightH2 11 0xc818ff1fb01c8190036bbcc8045b1fb979478ff20118
def w1259 : Vec := zWeightH2 13 0x9c44e1e70f3874174e20a371149c4086670e4223dcce1e7109f0
def w1260 : Vec := zWeightH2 13 0x9c44e1e70f3873d74e20b571609c409d670e4b83b7ce1e710a34
def w1261 : Vec := zWeightH2 18 0xf4243d08ff423fd08f81c63d09031237338cf42407533f423c451a67f5fd08fede81c472
def w1262 : Vec := zWeightH2 18 0xf4243d08ff423fd08f7d95bd090328b736f4f42409dc5f423c5cba69be7d08ff4241c2e0
def w1263 : Vec := zWeightH2 13 0x9c44e1e70f3875314e207db0649c4095e70e162428ce1e61090c
def w1264 : Vec := zWeightH2 13 0x9c44e1e70f3875064e208170769c40c9e70e1da43ace1e710904
def w1265 : Vec := zWeightH2 11 0xc818ff1fe3f6a5900a0d3ec802ff1f8725538ff0c2e6
def w1266 : Vec := zWeightH2 11 0xc818ff1fe3f671900a5d44c804071f89856b8ff202e2
def w1267 : Vec := zWeightH2 13 0x9c41b5e70f3879c400617f44ac0002090e78d7783f8602711387
def w1268 : Vec := zWeightH2 13 0x9c41b2670f3879c402f973448a0001f18f40d91853855a711387
def w1269 : Vec := zWeightH2 11 0x19031fe3fa998ff200e8c7f9016e63fc7f5307463f
def w1270 : Vec := zWeightH2 11 0x19031fe3fa618ff201bac7f901c063fc7f4c0dd63f
def w1271 : Vec := zWeightH2 11 0x19031fe3fa598ff201a8c7f901bb63fc7f4b0d463f
def w1272 : Vec := zWeightH2 11 0x19031fe3fa258ff20272c7f9020a63fc7f4493963f
def w1273 : Vec := zWeightH2 11 0x19031fe3fc800015c378c7eae31863fc7f901bc63f
def w1274 : Vec := zWeightH2 11 0x539031fe3fc800014f386c7e98b2063fc7f901ca63f
def w1275 : Vec := zWeightH2 11 0x19031fe3fc800ed5839cc7eac31363fc7f901ce63f
def w1276 : Vec := zWeightH2 11 0x4f9031fe3fc800455039cc7e99b2063fc7f901d463f
def w1277 : Vec := zWeightH2 11 0x18ff1fe3fc818ff204b8c7f9031fa81c7f9025c281
def w1278 : Vec := zWeightH2 11 0x78ff1fe3fc818ff204ccc7f9031fa95c7f902502a3
def w1279 : Vec := zWeightH2 11 0x18ff1fe3fc818ff204b2c7f9031fab3c7f902592b3
def w1280 : Vec := zWeightH2 11 0x38ff1fe3fc818ff204b4c7f9031fac5c7f902522cb
def w1281 : Vec := zWeightH2 11 0x18ff1fe3fc818ff204bec7f9031fad1c7f9025f2d1
def w1282 : Vec := zWeightH2 11 0x4f8ff1fe3fc7f8ff2063fc7f9031f9ecc7f8ff1fa28
def w1283 : Vec := zWeightH2 11 0x18ff1fe3fc7f8ff2063fc7f9031f9dcc7f8ff1f9dc
def w1284 : Vec := zWeightH2 11 0x8e31f800c8157d7a640000bd296e3fc7f9032063f
def w1285 : Vec := zWeightH2 11 0x9b31f800c815156b640000b5a84e3fc7f9032063f
def w1286 : Vec := zWeightH2 11 0x8bb1f800c815bd84640000c229ee3fc7f9032063f
def w1287 : Vec := zWeightH2 11 0x98b1f800c8154d75640000baa8ce3fc7f9032063f
def w1288 : Vec := zWeightH2 11 0x8a31f800c815ed8f640000c7aa6e3fc7f9032063f
def w1289 : Vec := zWeightH2 11 0x96b1f800c815857f640000bfa94e3fc7f9032063f
def w1290 : Vec := zWeightH2 13 0x25f270e3f19c44e1d5b53881f8ab694e33879c3ce22711387
def w1291 : Vec := zWeightH2 13 0x2a3270e48f9c44e1d535388247aa692073879c3ce22711387
def w1292 : Vec := zWeightH2 13 0x249a70e3a19c44e1d60d3881d0ac1964b3879c3ce22711387
def w1293 : Vec := zWeightH2 13 0x28d270e43f9c44e1d58938821fab1136b3879c3ce22711387
def w1294 : Vec := zWeightH2 11 0xb5b1f90fc818fdcb64021ee59e3e3fc7f9032063f
def w1295 : Vec := zWeightH2 11 0xcb31f943c818fdc0640286e01a8e3fc7f9032063f
def w1296 : Vec := zWeightH2 11 0xb131f8f7c818fdd26401eee91fde3fc7f9032063f
def w1297 : Vec := zWeightH2 11 0xc631f92bc818fdc7640256e39c2e3fc7f9032063f
def w1298 : Vec := zWeightH2 11 0x18ff1f8a96ef8ff2057e1539031f9fcc7eddebf1fc
def w1299 : Vec := zWeightH2 13 0x1fce1e70e3e14f1ce1e7111940004e2270e5b69c3af8e210662
def w1300 : Vec := zWeightH2 11 0x18ff1f8936ff8ff205961279031f9e2c7edfecb1e2
def w1301 : Vec := zWeightH2 11 0x6f1fc158f98ff2053882b9007b63fc7f1f29c63f
def w1302 : Vec := zWeightH2 11 0x2631fc279358ff2051a84f9008c63fc7f26a8d63f
def w1303 : Vec := zWeightH2 14 0x4c1c34e7317fdb0d3c3529289cc70d458830d3c34dff6a4a30d3
def w1304 : Vec := zWeightH2 14 0xb6c34e7c183530d3c35283a9f070d45ceb0d3c34e0d4a0eb0d3
def w1305 : Vec := zWeightH2 14 0x1739c34e6cd74a30d3a26b0d49b3689a672b0d3c34dd28c3530d3
def w1306 : Vec := zWeightH2 14 0x1377c34e64f786b0d39e530d4993e794656b0d3c34de1ac3530d3
def w1307 : Vec := zWeightH2 11 0xecf1fe3f66d8fe98640c7f4c2e763fc7ecdb2063f
def w1308 : Vec := zWeightH2 11 0xd171fe3f69d8fe87640c7f43aef63fc7ed3b2063f
def w1309 : Vec := zWeightH2 11 0xe371fe3f6798fe91640c7f48aea63fc7ecf32063f
def w1310 : Vec := zWeightH2 11 0xc771fe3f6a98fe80640c7f402f263fc7ed532063f
def w1311 : Vec := zWeightH2 11 0xd8f1fe3f6898fe8a640c7f452ed63fc7ed132063f
def w1312 : Vec := zWeightH2 11 0xbcf1fe3f6b98fe79640c7f3caf563fc7ed732063f
def w1313 : Vec := zWeightH2 13 0x282670f3875254e1df593889c3beb24c13879c3a92a711387
def w1314 : Vec := zWeightH2 13 0x22a670f38754c4e1de8d3889c3bd1a5213879c3aa62711387
def oldfive0 : Rows := ⟨0x3ffffffffffffffffffffff,0x3ffffffffffffffffffffff,0x3ffffffffffffffffffffff,0x3ffffffffffffffffffffff,0x3ffffffffffffffffffffff,0x3ffffffffffffffffffffff⟩
def livefive0 : Rows := ⟨0xfffffffffffffffffffffffffffffffffffffffffffff,0xfffffffffffffffffffffffffffffffffffffffffffff,0xfffffffffffffffffffffffffffffffffffffffffffff,0xfffffffffffffffffffffffffffffffffffffffffffff,0xfffffffffffffffffffffffffffffffffffffffffffff,0xfffffffffffffffffffffffffffffffffffffffffffff⟩
def q450 : Cell := ⟨false,false,false,41,5000,3,w0557,w0558⟩
def q451 : Cell := ⟨false,false,false,69,5000,4,w0559,w0560⟩
def q452 : Cell := ⟨false,false,false,70,2000,4,w0561,w0562⟩
def q453 : Cell := ⟨false,false,false,71,500,4,w0563,w0564⟩
def q454 : Cell := ⟨false,false,false,72,250,4,w0565,w0566⟩
def q455 : Cell := ⟨false,false,false,73,1000,4,w0567,w0568⟩
def q456 : Cell := ⟨false,false,false,74,5000,4,w0569,w0570⟩
def q457 : Cell := ⟨false,false,true,47,2000,0,w0571,w0572⟩
def q458 : Cell := ⟨false,false,true,48,500,0,w0573,w0574⟩
def q459 : Cell := ⟨false,false,true,49,500,0,w0573,w0574⟩
def q460 : Cell := ⟨false,false,true,50,500,0,w0573,w0574⟩
def q461 : Cell := ⟨false,false,true,51,500,0,w0573,w0574⟩
def q462 : Cell := ⟨false,false,true,52,100,0,w0575,w0576⟩
def q463 : Cell := ⟨false,false,true,53,100,0,w0575,w0576⟩
def q464 : Cell := ⟨false,false,true,54,100,0,w0575,w0576⟩
def q465 : Cell := ⟨false,false,true,55,100,0,w0575,w0576⟩
def q466 : Cell := ⟨false,false,true,56,100,0,w0575,w0576⟩
def q467 : Cell := ⟨false,false,true,57,100,0,w0575,w0576⟩
def q468 : Cell := ⟨false,false,true,58,500,0,w0577,w0578⟩
def q469 : Cell := ⟨false,false,true,59,500,0,w0577,w0578⟩
def q470 : Cell := ⟨false,false,true,60,500,0,w0577,w0578⟩
def q471 : Cell := ⟨false,false,true,61,500,0,w0577,w0578⟩
def q472 : Cell := ⟨false,false,true,62,500,0,w0577,w0578⟩
def q473 : Cell := ⟨false,false,true,63,500,0,w0579,w0580⟩
def q474 : Cell := ⟨false,false,true,64,250,0,w0581,w0582⟩
def q475 : Cell := ⟨false,false,true,65,250,0,w0581,w0582⟩
def q476 : Cell := ⟨false,false,true,66,250,0,w0581,w0582⟩
def q477 : Cell := ⟨false,false,true,67,250,0,w0581,w0582⟩
def q478 : Cell := ⟨false,false,true,68,250,0,w0581,w0582⟩
def q479 : Cell := ⟨false,false,true,69,250,0,w0581,w0582⟩
def q480 : Cell := ⟨false,false,true,70,250,0,w0581,w0582⟩
def q481 : Cell := ⟨false,false,true,71,250,0,w0581,w0582⟩
def g16 : List Cell := [q450,q451,q452,q453,q454,q455,q456,q457,q458,q459,q460,q461,q462,q463,q464,q465,q466,q467,q468,q469,q470,q471,q472,q473,q474,q475,q476,q477,q478,q479,q480,q481]
def q482 : Cell := ⟨false,false,true,72,250,0,w0581,w0582⟩
def q483 : Cell := ⟨false,false,true,73,250,0,w0581,w0582⟩
def q484 : Cell := ⟨false,false,true,74,250,0,w0581,w0582⟩
def q485 : Cell := ⟨false,false,true,75,250,0,w0581,w0582⟩
def q486 : Cell := ⟨false,false,true,76,250,0,w0581,w0582⟩
def q487 : Cell := ⟨false,false,true,77,100,0,w0583,w0584⟩
def q488 : Cell := ⟨false,false,true,78,100,0,w0583,w0584⟩
def q489 : Cell := ⟨false,false,true,79,100,0,w0583,w0584⟩
def q490 : Cell := ⟨false,false,true,80,100,0,w0583,w0584⟩
def q491 : Cell := ⟨false,false,true,81,100,0,w0583,w0584⟩
def q492 : Cell := ⟨false,false,true,82,100,0,w0583,w0584⟩
def q493 : Cell := ⟨false,false,true,83,100,0,w0583,w0584⟩
def q494 : Cell := ⟨false,false,true,84,100,0,w0583,w0584⟩
def q495 : Cell := ⟨false,false,true,85,100,0,w0583,w0584⟩
def q496 : Cell := ⟨false,false,true,86,100,0,w0583,w0584⟩
def q497 : Cell := ⟨false,false,true,87,100,0,w0583,w0584⟩
def q498 : Cell := ⟨false,false,true,88,100,0,w0583,w0584⟩
def q499 : Cell := ⟨false,false,true,89,100,0,w0583,w0584⟩
def q500 : Cell := ⟨false,true,false,0,250,3,w0585,w0586⟩
def q501 : Cell := ⟨false,true,false,1,250,3,w0585,w0586⟩
def q502 : Cell := ⟨false,true,false,2,250,3,w0585,w0586⟩
def q503 : Cell := ⟨false,true,false,3,250,3,w0585,w0586⟩
def q504 : Cell := ⟨false,true,false,4,100,3,w0587,w0588⟩
def q505 : Cell := ⟨false,true,false,5,100,3,w0587,w0588⟩
def q506 : Cell := ⟨false,true,false,6,100,3,w0587,w0588⟩
def q507 : Cell := ⟨false,true,false,7,250,3,w0589,w0590⟩
def q508 : Cell := ⟨false,true,false,8,500,3,w0591,w0592⟩
def q509 : Cell := ⟨false,true,false,9,500,3,w0593,w0594⟩
def q510 : Cell := ⟨false,true,false,10,2000,3,w0595,w0596⟩
def q511 : Cell := ⟨false,true,false,11,5000,3,w0597,w0598⟩
def q512 : Cell := ⟨false,true,false,47,2000,4,w0599,w0600⟩
def q513 : Cell := ⟨false,true,false,48,250,4,w0601,w0602⟩
def g17 : List Cell := [q482,q483,q484,q485,q486,q487,q488,q489,q490,q491,q492,q493,q494,q495,q496,q497,q498,q499,q500,q501,q502,q503,q504,q505,q506,q507,q508,q509,q510,q511,q512,q513]
def q514 : Cell := ⟨false,true,false,49,250,4,w0601,w0602⟩
def q515 : Cell := ⟨false,true,false,50,250,4,w0601,w0602⟩
def q516 : Cell := ⟨false,true,false,51,250,4,w0601,w0602⟩
def q517 : Cell := ⟨false,true,false,52,250,4,w0601,w0602⟩
def q518 : Cell := ⟨false,true,false,53,500,4,w0603,w0604⟩
def q519 : Cell := ⟨false,true,false,54,250,4,w0605,w0606⟩
def q520 : Cell := ⟨false,true,false,55,250,4,w0605,w0606⟩
def q521 : Cell := ⟨false,true,false,56,100,4,w0607,w0608⟩
def q522 : Cell := ⟨false,true,false,57,100,4,w0607,w0608⟩
def q523 : Cell := ⟨false,true,false,58,100,4,w0609,w0610⟩
def q524 : Cell := ⟨false,true,false,59,100,4,w0609,w0610⟩
def q525 : Cell := ⟨false,true,false,60,2000,4,w0611,w0612⟩
def q526 : Cell := ⟨false,true,false,61,1000,4,w0613,w0614⟩
def q527 : Cell := ⟨false,true,false,62,1000,4,w0615,w0616⟩
def q528 : Cell := ⟨false,true,true,0,250,1,w0617,w0618⟩
def q529 : Cell := ⟨false,true,true,1,250,1,w0617,w0618⟩
def q530 : Cell := ⟨false,true,true,2,250,1,w0619,w0620⟩
def q531 : Cell := ⟨false,true,true,3,250,1,w0619,w0620⟩
def q532 : Cell := ⟨false,true,true,4,500,1,w0621,w0622⟩
def q533 : Cell := ⟨false,true,true,5,1000,1,w0623,w0624⟩
def q534 : Cell := ⟨false,true,true,6,500,1,w0625,w0626⟩
def q535 : Cell := ⟨false,true,true,7,500,1,w0627,w0628⟩
def q536 : Cell := ⟨false,true,true,8,1000,1,w0629,w0630⟩
def q537 : Cell := ⟨false,true,true,9,500,1,w0631,w0632⟩
def q538 : Cell := ⟨false,true,true,10,1000,1,w0633,w0634⟩
def q539 : Cell := ⟨false,true,true,11,500,1,w0635,w0636⟩
def q540 : Cell := ⟨false,true,true,12,2000,1,w0637,w0638⟩
def q541 : Cell := ⟨false,true,true,13,500,1,w0639,w0640⟩
def q542 : Cell := ⟨false,true,true,14,1000,1,w0641,w0642⟩
def q543 : Cell := ⟨false,true,true,15,2000,1,w0643,w0644⟩
def q544 : Cell := ⟨false,true,true,16,1000,1,w0645,w0646⟩
def q545 : Cell := ⟨false,true,true,17,5000,1,w0647,w0648⟩
def g18 : List Cell := [q514,q515,q516,q517,q518,q519,q520,q521,q522,q523,q524,q525,q526,q527,q528,q529,q530,q531,q532,q533,q534,q535,q536,q537,q538,q539,q540,q541,q542,q543,q544,q545]
def q546 : Cell := ⟨false,true,true,18,5000,1,w0649,w0650⟩
def q547 : Cell := ⟨false,true,true,19,5000,1,w0651,w0652⟩
def q548 : Cell := ⟨false,true,true,20,5000,1,w0653,w0654⟩
def q549 : Cell := ⟨false,true,true,21,2000,1,w0655,w0656⟩
def q550 : Cell := ⟨false,true,true,22,1000,1,w0657,w0658⟩
def q551 : Cell := ⟨false,true,true,23,1000,1,w0659,w0660⟩
def q552 : Cell := ⟨false,true,true,24,1000,1,w0661,w0662⟩
def q553 : Cell := ⟨false,true,true,25,2000,1,w0663,w0664⟩
def q554 : Cell := ⟨false,true,true,26,1000,1,w0665,w0666⟩
def q555 : Cell := ⟨false,true,true,27,500,1,w0667,w0668⟩
def q556 : Cell := ⟨false,true,true,28,250,1,w0669,w0670⟩
def q557 : Cell := ⟨false,true,true,29,250,1,w0671,w0672⟩
def q558 : Cell := ⟨false,true,true,30,250,1,w0673,w0674⟩
def q559 : Cell := ⟨false,true,true,31,100,1,w0675,w0676⟩
def q560 : Cell := ⟨false,true,true,32,100,1,w0677,w0678⟩
def q561 : Cell := ⟨false,true,true,33,32,1,w0679,w0680⟩
def q562 : Cell := ⟨false,true,true,34,1000,3,w0681,w0682⟩
def q563 : Cell := ⟨false,true,true,35,32,3,w0683,w0684⟩
def q564 : Cell := ⟨false,true,true,36,32,4,w0685,w0686⟩
def q565 : Cell := ⟨false,true,true,37,100,5,w0687,w0688⟩
def q566 : Cell := ⟨false,true,true,38,32,5,w0689,w0690⟩
def q567 : Cell := ⟨false,true,true,39,250,6,w0691,w0692⟩
def q568 : Cell := ⟨false,true,true,40,100,6,w0693,w0694⟩
def q569 : Cell := ⟨false,true,true,41,250,6,w0695,w0696⟩
def q570 : Cell := ⟨false,true,true,42,100,6,w0697,w0698⟩
def q571 : Cell := ⟨false,true,true,43,32,5,w0699,w0700⟩
def q572 : Cell := ⟨false,true,true,44,250,5,w0701,w0702⟩
def q573 : Cell := ⟨false,true,true,45,32,4,w0703,w0704⟩
def q574 : Cell := ⟨false,true,true,46,100,4,w0705,w0706⟩
def q575 : Cell := ⟨false,true,true,47,100,3,w0707,w0708⟩
def q576 : Cell := ⟨false,true,true,48,100,2,w0709,w0710⟩
def q577 : Cell := ⟨false,true,true,49,100,1,w0711,w0712⟩
def g19 : List Cell := [q546,q547,q548,q549,q550,q551,q552,q553,q554,q555,q556,q557,q558,q559,q560,q561,q562,q563,q564,q565,q566,q567,q568,q569,q570,q571,q572,q573,q574,q575,q576,q577]
def q578 : Cell := ⟨false,true,true,50,50000,1,w0713,w0714⟩
def q579 : Cell := ⟨false,true,true,52,500,0,w0715,w0716⟩
def q580 : Cell := ⟨false,true,true,53,500,0,w0715,w0716⟩
def q581 : Cell := ⟨false,true,true,54,500,0,w0717,w0718⟩
def q582 : Cell := ⟨false,true,true,55,100,0,w0719,w0720⟩
def q583 : Cell := ⟨false,true,true,56,100,0,w0719,w0720⟩
def q584 : Cell := ⟨false,true,true,57,100,0,w0719,w0720⟩
def q585 : Cell := ⟨false,true,true,58,100,0,w0719,w0720⟩
def q586 : Cell := ⟨false,true,true,59,500,0,w0717,w0718⟩
def q587 : Cell := ⟨false,true,true,60,500,0,w0717,w0718⟩
def q588 : Cell := ⟨false,true,true,61,100,0,w0721,w0722⟩
def q589 : Cell := ⟨false,true,true,62,32,0,w0723,w0724⟩
def q590 : Cell := ⟨false,true,true,63,32,0,w0725,w0726⟩
def q591 : Cell := ⟨false,true,true,64,32,0,w0727,w0728⟩
def q592 : Cell := ⟨false,true,true,65,100,0,w0729,w0730⟩
def q593 : Cell := ⟨false,true,true,66,32,0,w0731,w0732⟩
def q594 : Cell := ⟨false,true,true,67,32,0,w0733,w0734⟩
def q595 : Cell := ⟨false,true,true,68,100,0,w0735,w0736⟩
def q596 : Cell := ⟨false,true,true,69,100,0,w0737,w0738⟩
def q597 : Cell := ⟨false,true,true,70,32,0,w0739,w0740⟩
def q598 : Cell := ⟨false,true,true,71,100,0,w0741,w0742⟩
def q599 : Cell := ⟨false,true,true,72,100,0,w0743,w0744⟩
def q600 : Cell := ⟨false,true,true,73,100,0,w0745,w0746⟩
def q601 : Cell := ⟨false,true,true,74,32,0,w0747,w0748⟩
def q602 : Cell := ⟨false,true,true,75,100,0,w0749,w0750⟩
def q603 : Cell := ⟨false,true,true,76,250,0,w0751,w0752⟩
def q604 : Cell := ⟨false,true,true,77,1000,1,w0753,w0754⟩
def q605 : Cell := ⟨false,true,true,78,100,1,w0755,w0756⟩
def q606 : Cell := ⟨false,true,true,79,32,1,w0757,w0758⟩
def q607 : Cell := ⟨false,true,true,80,32,2,w0759,w0760⟩
def q608 : Cell := ⟨false,true,true,81,32,2,w0759,w0760⟩
def q609 : Cell := ⟨false,true,true,82,32,2,w0759,w0760⟩
def g20 : List Cell := [q578,q579,q580,q581,q582,q583,q584,q585,q586,q587,q588,q589,q590,q591,q592,q593,q594,q595,q596,q597,q598,q599,q600,q601,q602,q603,q604,q605,q606,q607,q608,q609]
def q610 : Cell := ⟨false,true,true,83,32,2,w0759,w0760⟩
def q611 : Cell := ⟨false,true,true,84,100,4,w0761,w0762⟩
def q612 : Cell := ⟨false,true,true,85,32,4,w0763,w0764⟩
def q613 : Cell := ⟨false,true,true,86,32,4,w0763,w0764⟩
def q614 : Cell := ⟨false,true,true,87,32,4,w0763,w0764⟩
def q615 : Cell := ⟨false,true,true,88,32,4,w0763,w0764⟩
def q616 : Cell := ⟨false,true,true,89,32,4,w0763,w0764⟩
def q617 : Cell := ⟨true,true,false,0,100,10,w0765,w0766⟩
def q618 : Cell := ⟨true,true,false,1,250,10,w0767,w0768⟩
def q619 : Cell := ⟨true,true,false,2,32,9,w0769,w0770⟩
def q620 : Cell := ⟨true,true,false,3,100,9,w0771,w0772⟩
def q621 : Cell := ⟨true,true,false,4,500,9,w0773,w0774⟩
def q622 : Cell := ⟨true,true,false,5,100,8,w0775,w0776⟩
def q623 : Cell := ⟨true,true,false,6,100,8,w0777,w0778⟩
def q624 : Cell := ⟨true,true,false,7,250,8,w0779,w0780⟩
def q625 : Cell := ⟨true,true,false,8,32,7,w0781,w0782⟩
def q626 : Cell := ⟨true,true,false,9,500,7,w0783,w0784⟩
def q627 : Cell := ⟨true,true,false,10,2000,7,w0785,w0786⟩
def q628 : Cell := ⟨true,true,false,11,32,6,w0787,w0788⟩
def q629 : Cell := ⟨true,true,false,12,100,6,w0789,w0790⟩
def q630 : Cell := ⟨true,true,false,13,500,6,w0791,w0792⟩
def q631 : Cell := ⟨true,true,false,14,32,5,w0793,w0794⟩
def q632 : Cell := ⟨true,true,false,15,100,5,w0795,w0796⟩
def q633 : Cell := ⟨true,true,false,16,250,5,w0797,w0798⟩
def q634 : Cell := ⟨true,true,false,17,100,4,w0799,w0800⟩
def q635 : Cell := ⟨true,true,false,18,32,4,w0801,w0802⟩
def q636 : Cell := ⟨true,true,false,19,32,4,w0803,w0804⟩
def q637 : Cell := ⟨true,true,false,20,100,4,w0805,w0806⟩
def q638 : Cell := ⟨true,true,false,21,100,4,w0807,w0808⟩
def q639 : Cell := ⟨true,true,false,22,100,4,w0807,w0808⟩
def q640 : Cell := ⟨true,true,false,23,250,4,w0809,w0810⟩
def q641 : Cell := ⟨true,true,false,24,250,4,w0809,w0810⟩
def g21 : List Cell := [q610,q611,q612,q613,q614,q615,q616,q617,q618,q619,q620,q621,q622,q623,q624,q625,q626,q627,q628,q629,q630,q631,q632,q633,q634,q635,q636,q637,q638,q639,q640,q641]
def q642 : Cell := ⟨true,true,false,25,250,4,w0811,w0812⟩
def q643 : Cell := ⟨true,true,false,26,100,4,w0813,w0814⟩
def q644 : Cell := ⟨true,true,false,27,250,4,w0815,w0816⟩
def q645 : Cell := ⟨true,true,false,28,1000,4,w0817,w0818⟩
def q646 : Cell := ⟨true,true,false,29,250,4,w0819,w0820⟩
def q647 : Cell := ⟨true,true,false,30,500,4,w0821,w0822⟩
def q648 : Cell := ⟨true,true,false,31,5000,4,w0823,w0824⟩
def q649 : Cell := ⟨true,true,false,32,5000,4,w0825,w0826⟩
def q650 : Cell := ⟨true,true,false,35,25000,4,w0827,w0828⟩
def q651 : Cell := ⟨true,true,false,36,2000,4,w0829,w0830⟩
def q652 : Cell := ⟨true,true,false,37,500,4,w0831,w0832⟩
def q653 : Cell := ⟨true,true,false,38,1000,4,w0833,w0834⟩
def q654 : Cell := ⟨true,true,false,39,2000,4,w0835,w0836⟩
def q655 : Cell := ⟨true,true,false,40,500,4,w0837,w0838⟩
def q656 : Cell := ⟨true,true,false,41,500,4,w0837,w0838⟩
def q657 : Cell := ⟨true,true,false,42,500,4,w0837,w0838⟩
def q658 : Cell := ⟨true,true,false,43,1000,4,w0839,w0840⟩
def q659 : Cell := ⟨true,true,false,44,1000,4,w0839,w0840⟩
def q660 : Cell := ⟨true,true,false,45,2000,4,w0841,w0842⟩
def q661 : Cell := ⟨true,true,false,46,100,4,w0843,w0844⟩
def q662 : Cell := ⟨true,true,false,47,100,4,w0843,w0844⟩
def q663 : Cell := ⟨true,true,false,48,250,4,w0845,w0846⟩
def q664 : Cell := ⟨true,true,false,49,500,4,w0847,w0848⟩
def q665 : Cell := ⟨true,true,false,50,100,4,w0849,w0850⟩
def q666 : Cell := ⟨true,true,false,51,250,4,w0851,w0852⟩
def q667 : Cell := ⟨true,true,false,52,500,4,w0853,w0854⟩
def q668 : Cell := ⟨true,true,false,53,500,4,w0855,w0856⟩
def q669 : Cell := ⟨true,true,false,54,2000,4,w0857,w0858⟩
def q670 : Cell := ⟨true,true,false,68,1000,5,w0859,w0860⟩
def q671 : Cell := ⟨true,true,false,69,1000,5,w0861,w0862⟩
def q672 : Cell := ⟨true,true,false,70,1000,5,w0863,w0864⟩
def q673 : Cell := ⟨true,true,false,71,1000,5,w0863,w0864⟩
def g22 : List Cell := [q642,q643,q644,q645,q646,q647,q648,q649,q650,q651,q652,q653,q654,q655,q656,q657,q658,q659,q660,q661,q662,q663,q664,q665,q666,q667,q668,q669,q670,q671,q672,q673]
def q674 : Cell := ⟨true,true,false,72,250,5,w0865,w0866⟩
def q675 : Cell := ⟨true,true,false,73,250,5,w0865,w0866⟩
def q676 : Cell := ⟨true,true,false,74,250,5,w0865,w0866⟩
def q677 : Cell := ⟨true,true,false,75,500,5,w0867,w0868⟩
def q678 : Cell := ⟨true,true,false,76,500,5,w0867,w0868⟩
def q679 : Cell := ⟨true,true,false,77,500,5,w0867,w0868⟩
def q680 : Cell := ⟨true,true,false,78,500,5,w0867,w0868⟩
def q681 : Cell := ⟨true,true,false,79,250,5,w0869,w0870⟩
def q682 : Cell := ⟨true,true,false,80,250,5,w0869,w0870⟩
def q683 : Cell := ⟨true,true,false,81,500,5,w0867,w0868⟩
def q684 : Cell := ⟨true,true,false,82,500,5,w0867,w0868⟩
def q685 : Cell := ⟨true,true,false,83,500,5,w0867,w0868⟩
def q686 : Cell := ⟨true,true,false,84,100,5,w0871,w0872⟩
def q687 : Cell := ⟨true,true,false,85,100,5,w0871,w0872⟩
def q688 : Cell := ⟨true,true,false,86,100,5,w0871,w0872⟩
def q689 : Cell := ⟨true,true,false,87,100,5,w0871,w0872⟩
def q690 : Cell := ⟨true,true,false,88,100,5,w0871,w0872⟩
def q691 : Cell := ⟨true,true,false,89,100,5,w0871,w0872⟩
def q692 : Cell := ⟨true,true,true,0,250,5,w0873,w0874⟩
def q693 : Cell := ⟨true,true,true,1,32,4,w0875,w0876⟩
def q694 : Cell := ⟨true,true,true,2,100,4,w0877,w0878⟩
def q695 : Cell := ⟨true,true,true,3,25000,4,w0879,w0880⟩
def q696 : Cell := ⟨true,true,true,4,100,3,w0881,w0882⟩
def q697 : Cell := ⟨true,true,true,5,100,3,w0883,w0884⟩
def q698 : Cell := ⟨true,true,true,6,32,2,w0885,w0886⟩
def q699 : Cell := ⟨true,true,true,7,32,2,w0887,w0888⟩
def q700 : Cell := ⟨true,true,true,8,100,2,w0889,w0890⟩
def q701 : Cell := ⟨true,true,true,9,250,2,w0891,w0892⟩
def q702 : Cell := ⟨true,true,true,10,25000,2,w0893,w0894⟩
def q703 : Cell := ⟨true,true,true,28,5000,1,w0895,w0896⟩
def q704 : Cell := ⟨true,true,true,29,250,1,w0897,w0898⟩
def q705 : Cell := ⟨true,true,true,30,1000,1,w0899,w0900⟩
def g23 : List Cell := [q674,q675,q676,q677,q678,q679,q680,q681,q682,q683,q684,q685,q686,q687,q688,q689,q690,q691,q692,q693,q694,q695,q696,q697,q698,q699,q700,q701,q702,q703,q704,q705]
def q706 : Cell := ⟨true,true,true,31,500,1,w0901,w0902⟩
def q707 : Cell := ⟨true,true,true,32,500,1,w0901,w0902⟩
def q708 : Cell := ⟨true,true,true,33,250,1,w0903,w0904⟩
def q709 : Cell := ⟨true,true,true,34,250,1,w0903,w0904⟩
def q710 : Cell := ⟨true,true,true,35,100,1,w0905,w0906⟩
def q711 : Cell := ⟨true,true,true,36,100,1,w0905,w0906⟩
def q712 : Cell := ⟨true,true,true,37,100,1,w0905,w0906⟩
def q713 : Cell := ⟨true,true,true,38,100,1,w0905,w0906⟩
def q714 : Cell := ⟨true,true,true,39,100,1,w0905,w0906⟩
def q715 : Cell := ⟨true,true,true,40,250,1,w0903,w0904⟩
def q716 : Cell := ⟨true,true,true,41,100,1,w0907,w0908⟩
def q717 : Cell := ⟨true,true,true,42,100,1,w0907,w0908⟩
def q718 : Cell := ⟨true,true,true,43,100,1,w0907,w0908⟩
def q719 : Cell := ⟨true,true,true,44,100,1,w0907,w0908⟩
def q720 : Cell := ⟨true,true,true,45,100,1,w0907,w0908⟩
def q721 : Cell := ⟨true,true,true,46,100,1,w0907,w0908⟩
def q722 : Cell := ⟨true,true,true,47,100,1,w0909,w0910⟩
def q723 : Cell := ⟨true,true,true,48,100,1,w0909,w0910⟩
def q724 : Cell := ⟨true,true,true,49,100,1,w0909,w0910⟩
def q725 : Cell := ⟨true,true,true,50,250,1,w0911,w0912⟩
def q726 : Cell := ⟨true,true,true,51,250,3,w0913,w0914⟩
def q727 : Cell := ⟨true,true,true,52,32,3,w0915,w0916⟩
def q728 : Cell := ⟨true,true,true,53,32,3,w0915,w0916⟩
def q729 : Cell := ⟨true,true,true,54,32,3,w0915,w0916⟩
def q730 : Cell := ⟨true,true,true,55,100,3,w0917,w0918⟩
def q731 : Cell := ⟨true,true,true,56,32,6,w0919,w0920⟩
def q732 : Cell := ⟨true,true,true,57,32,7,w0921,w0922⟩
def q733 : Cell := ⟨true,true,true,58,32,7,w0923,w0924⟩
def q734 : Cell := ⟨true,true,true,59,100,8,w0925,w0926⟩
def q735 : Cell := ⟨true,true,true,60,32,8,w0927,w0928⟩
def q736 : Cell := ⟨true,true,true,61,32,8,w0929,w0930⟩
def q737 : Cell := ⟨true,true,true,62,100,8,w0931,w0932⟩
def g24 : List Cell := [q706,q707,q708,q709,q710,q711,q712,q713,q714,q715,q716,q717,q718,q719,q720,q721,q722,q723,q724,q725,q726,q727,q728,q729,q730,q731,q732,q733,q734,q735,q736,q737]
def q738 : Cell := ⟨true,true,true,63,32,8,w0933,w0934⟩
def q739 : Cell := ⟨true,true,true,64,32,8,w0935,w0936⟩
def q740 : Cell := ⟨true,true,true,65,32,8,w0937,w0938⟩
def q741 : Cell := ⟨true,true,true,66,100,8,w0939,w0940⟩
def q742 : Cell := ⟨true,true,true,67,250,8,w0941,w0942⟩
def q743 : Cell := ⟨true,true,true,68,32,7,w0943,w0944⟩
def q744 : Cell := ⟨true,true,true,69,100,7,w0945,w0946⟩
def q745 : Cell := ⟨true,true,true,70,32,6,w0947,w0948⟩
def q746 : Cell := ⟨true,true,true,71,32,6,w0949,w0950⟩
def q747 : Cell := ⟨true,true,true,72,250,6,w0951,w0952⟩
def q748 : Cell := ⟨true,true,true,73,32,5,w0953,w0954⟩
def q749 : Cell := ⟨true,true,true,74,32,5,w0955,w0956⟩
def q750 : Cell := ⟨true,true,true,75,32,5,w0957,w0958⟩
def q751 : Cell := ⟨true,true,true,76,32,4,w0959,w0960⟩
def q752 : Cell := ⟨true,true,true,77,32,4,w0959,w0960⟩
def q753 : Cell := ⟨true,true,true,78,32,4,w0961,w0962⟩
def q754 : Cell := ⟨true,true,true,79,32,4,w0963,w0964⟩
def q755 : Cell := ⟨true,true,true,80,100,4,w0965,w0966⟩
def q756 : Cell := ⟨true,true,true,81,100,4,w0967,w0968⟩
def q757 : Cell := ⟨true,true,true,82,100,4,w0969,w0970⟩
def q758 : Cell := ⟨true,true,true,83,250,4,w0971,w0972⟩
def q759 : Cell := ⟨true,true,true,84,500,4,w0973,w0974⟩
def q760 : Cell := ⟨true,true,true,85,500,4,w0975,w0976⟩
def q761 : Cell := ⟨true,true,true,86,500,4,w0977,w0978⟩
def q762 : Cell := ⟨true,true,true,87,250,4,w0979,w0980⟩
def q763 : Cell := ⟨true,true,true,88,100,4,w0981,w0982⟩
def q764 : Cell := ⟨true,true,true,89,100,4,w0981,w0982⟩
def g25 : List Cell := [q738,q739,q740,q741,q742,q743,q744,q745,q746,q747,q748,q749,q750,q751,q752,q753,q754,q755,q756,q757,q758,q759,q760,q761,q762,q763,q764]
def stagefive0 : Stage := ⟨oldfive0,livefive0,g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25⟩
def endfive0 : Rows := ⟨0x3fff81ffffffdffffffffff,0x7fffffffffff,0x3ffffff80007ffffffff000,0x8000000000000,0xfff80000600000000,0xffff800⟩
def oldfive1 : Rows := ⟨0x3fff81ffffffdffffffffff,0x7fffffffffff,0x3ffffff80007ffffffff000,0x8000000000000,0xfff80000600000000,0xffff800⟩
def livefive1 : Rows := ⟨0xfffffffffffffffff83fffffff83fffffffffffffffff,0xfffffffffffe000000000000000000000ffffffffffff,0x1ffffffffe0003fffffffffffff8000fffffffff000,0x300000000000000000018000000000000,0xe00003fff00000000001fff80000e00000000,0x3ffff0000000000000000000000000000001ffff800⟩
def q765 : Cell := ⟨false,false,false,0,100,58,w0983,w0984⟩
def q766 : Cell := ⟨false,false,false,1,32,52,w0985,w0986⟩
def q767 : Cell := ⟨false,false,false,2,32,51,w0987,w0988⟩
def q768 : Cell := ⟨false,false,false,3,100,45,w0989,w0990⟩
def q769 : Cell := ⟨false,false,false,4,100,39,w0991,w0992⟩
def q770 : Cell := ⟨false,false,false,5,32,35,w0993,w0994⟩
def q771 : Cell := ⟨false,false,false,6,5000,34,w0995,w0996⟩
def q772 : Cell := ⟨false,false,false,7,32,32,w0997,w0998⟩
def q773 : Cell := ⟨false,false,false,8,100,31,w0999,w1000⟩
def q774 : Cell := ⟨false,false,false,9,100,32,w1001,w1002⟩
def q775 : Cell := ⟨false,false,false,10,100,23,w1003,w1004⟩
def q776 : Cell := ⟨false,false,false,11,100,26,w1005,w1006⟩
def q777 : Cell := ⟨false,false,false,12,32,26,w1007,w1008⟩
def q778 : Cell := ⟨false,false,false,13,32,26,w1007,w1008⟩
def q779 : Cell := ⟨false,false,false,14,32,26,w1007,w1008⟩
def q780 : Cell := ⟨false,false,false,15,32,26,w1007,w1008⟩
def q781 : Cell := ⟨false,false,false,16,32,26,w1007,w1008⟩
def q782 : Cell := ⟨false,false,false,17,32,26,w1007,w1008⟩
def q783 : Cell := ⟨false,false,false,18,32,73,w1009,w1010⟩
def q784 : Cell := ⟨false,false,false,19,32,73,w1009,w1010⟩
def q785 : Cell := ⟨false,false,false,20,32,73,w1009,w1010⟩
def q786 : Cell := ⟨false,false,false,21,32,73,w1009,w1010⟩
def q787 : Cell := ⟨false,false,false,22,32,73,w1009,w1010⟩
def q788 : Cell := ⟨false,false,false,23,32,73,w1009,w1010⟩
def q789 : Cell := ⟨false,false,false,24,32,73,w1009,w1010⟩
def q790 : Cell := ⟨false,false,false,25,32,73,w1009,w1010⟩
def q791 : Cell := ⟨false,false,false,26,32,73,w1009,w1010⟩
def q792 : Cell := ⟨false,false,false,27,32,73,w1009,w1010⟩
def q793 : Cell := ⟨false,false,false,28,32,73,w1009,w1010⟩
def q794 : Cell := ⟨false,false,false,29,32,73,w1009,w1010⟩
def q795 : Cell := ⟨false,false,false,30,32,73,w1009,w1010⟩
def q796 : Cell := ⟨false,false,false,31,32,73,w1009,w1010⟩
def g26 : List Cell := [q765,q766,q767,q768,q769,q770,q771,q772,q773,q774,q775,q776,q777,q778,q779,q780,q781,q782,q783,q784,q785,q786,q787,q788,q789,q790,q791,q792,q793,q794,q795,q796]
def q797 : Cell := ⟨false,false,false,32,32,73,w1009,w1010⟩
def q798 : Cell := ⟨false,false,false,33,32,73,w1009,w1010⟩
def q799 : Cell := ⟨false,false,false,34,32,73,w1009,w1010⟩
def q800 : Cell := ⟨false,false,false,35,32,73,w1009,w1010⟩
def q801 : Cell := ⟨false,false,false,36,32,73,w1009,w1010⟩
def q802 : Cell := ⟨false,false,false,37,32,73,w1009,w1010⟩
def q803 : Cell := ⟨false,false,false,38,32,73,w1009,w1010⟩
def q804 : Cell := ⟨false,false,false,39,32,73,w1009,w1010⟩
def q805 : Cell := ⟨false,false,false,40,32,73,w1009,w1010⟩
def q806 : Cell := ⟨false,false,false,42,32,276,w1011,w1012⟩
def q807 : Cell := ⟨false,false,false,43,32,276,w1011,w1012⟩
def q808 : Cell := ⟨false,false,false,44,32,276,w1011,w1012⟩
def q809 : Cell := ⟨false,false,false,45,32,276,w1011,w1012⟩
def q810 : Cell := ⟨false,false,false,46,32,276,w1011,w1012⟩
def q811 : Cell := ⟨false,false,false,47,100,290,w1013,w1014⟩
def q812 : Cell := ⟨false,false,false,48,100,291,w1015,w1016⟩
def q813 : Cell := ⟨false,false,false,49,250,291,w1017,w1018⟩
def q814 : Cell := ⟨false,false,false,50,32,290,w1019,w1020⟩
def q815 : Cell := ⟨false,false,false,51,100,289,w1021,w1022⟩
def q816 : Cell := ⟨false,false,false,52,32,287,w1023,w1024⟩
def q817 : Cell := ⟨false,false,false,53,100,285,w1025,w1026⟩
def q818 : Cell := ⟨false,false,false,54,32,282,w1027,w1028⟩
def q819 : Cell := ⟨false,false,false,55,100,279,w1029,w1030⟩
def q820 : Cell := ⟨false,false,false,56,100,275,w1031,w1032⟩
def q821 : Cell := ⟨false,false,false,57,100,271,w1033,w1034⟩
def q822 : Cell := ⟨false,false,false,58,100,266,w1035,w1036⟩
def q823 : Cell := ⟨false,false,false,59,32,260,w1037,w1038⟩
def q824 : Cell := ⟨false,false,false,60,500,255,w1039,w1040⟩
def q825 : Cell := ⟨false,false,false,61,32,248,w1041,w1042⟩
def q826 : Cell := ⟨false,false,false,62,32,233,w1043,w1044⟩
def q827 : Cell := ⟨false,false,false,63,32,224,w1045,w1046⟩
def q828 : Cell := ⟨false,false,false,64,32,217,w1047,w1048⟩
def g27 : List Cell := [q797,q798,q799,q800,q801,q802,q803,q804,q805,q806,q807,q808,q809,q810,q811,q812,q813,q814,q815,q816,q817,q818,q819,q820,q821,q822,q823,q824,q825,q826,q827,q828]
def q829 : Cell := ⟨false,false,false,65,32,209,w1049,w1050⟩
def q830 : Cell := ⟨false,false,false,66,32,205,w1051,w1052⟩
def q831 : Cell := ⟨false,false,false,67,32,211,w1053,w1054⟩
def q832 : Cell := ⟨false,false,false,68,32,203,w1055,w1056⟩
def q833 : Cell := ⟨false,false,false,75,100,11,w1057,w1058⟩
def q834 : Cell := ⟨false,false,false,76,100,11,w1059,w1060⟩
def q835 : Cell := ⟨false,false,false,77,100,11,w1059,w1060⟩
def q836 : Cell := ⟨false,false,false,78,100,13,w1061,w1062⟩
def q837 : Cell := ⟨false,false,false,79,32,13,w1063,w1064⟩
def q838 : Cell := ⟨false,false,false,80,100,76,w1065,w1066⟩
def q839 : Cell := ⟨false,false,false,81,32,67,w1067,w1068⟩
def q840 : Cell := ⟨false,false,false,82,32,58,w1069,w1070⟩
def q841 : Cell := ⟨false,false,false,83,32,49,w1071,w1072⟩
def q842 : Cell := ⟨false,false,false,84,100,43,w1073,w1074⟩
def q843 : Cell := ⟨false,false,false,85,100,14,w1075,w1076⟩
def q844 : Cell := ⟨false,false,false,86,32,14,w1077,w1078⟩
def q845 : Cell := ⟨false,false,false,87,32,14,w1077,w1078⟩
def q846 : Cell := ⟨false,false,false,88,32,14,w1077,w1078⟩
def q847 : Cell := ⟨false,false,false,89,32,14,w1077,w1078⟩
def q848 : Cell := ⟨false,false,true,0,250,158,w1079,w1080⟩
def q849 : Cell := ⟨false,false,true,1,32,150,w1081,w1082⟩
def q850 : Cell := ⟨false,false,true,2,1000,151,w1083,w1084⟩
def q851 : Cell := ⟨false,false,true,3,32,134,w1085,w1086⟩
def q852 : Cell := ⟨false,false,true,4,32,124,w1087,w1088⟩
def q853 : Cell := ⟨false,false,true,5,100,121,w1089,w1090⟩
def q854 : Cell := ⟨false,false,true,6,100,117,w1091,w1092⟩
def q855 : Cell := ⟨false,false,true,7,32,111,w1093,w1094⟩
def q856 : Cell := ⟨false,false,true,8,32,107,w1095,w1096⟩
def q857 : Cell := ⟨false,false,true,9,100,104,w1097,w1098⟩
def q858 : Cell := ⟨false,false,true,10,32,39,w1099,w1100⟩
def q859 : Cell := ⟨false,false,true,11,100,38,w1101,w1102⟩
def q860 : Cell := ⟨false,false,true,12,32,37,w1103,w1104⟩
def g28 : List Cell := [q829,q830,q831,q832,q833,q834,q835,q836,q837,q838,q839,q840,q841,q842,q843,q844,q845,q846,q847,q848,q849,q850,q851,q852,q853,q854,q855,q856,q857,q858,q859,q860]
def q861 : Cell := ⟨false,false,true,13,32,36,w1105,w1106⟩
def q862 : Cell := ⟨false,false,true,14,32,35,w1107,w1108⟩
def q863 : Cell := ⟨false,false,true,15,250,34,w1109,w1110⟩
def q864 : Cell := ⟨false,false,true,16,32,32,w1111,w1112⟩
def q865 : Cell := ⟨false,false,true,17,32,31,w1113,w1114⟩
def q866 : Cell := ⟨false,false,true,18,32,29,w1115,w1116⟩
def q867 : Cell := ⟨false,false,true,19,32,27,w1117,w1118⟩
def q868 : Cell := ⟨false,false,true,20,32,25,w1119,w1120⟩
def q869 : Cell := ⟨false,false,true,21,32,23,w1121,w1122⟩
def q870 : Cell := ⟨false,false,true,22,32,21,w1123,w1124⟩
def q871 : Cell := ⟨false,false,true,23,32,19,w1125,w1126⟩
def q872 : Cell := ⟨false,false,true,24,32,17,w1127,w1128⟩
def q873 : Cell := ⟨false,false,true,25,32,15,w1129,w1130⟩
def q874 : Cell := ⟨false,false,true,26,32,13,w1131,w1132⟩
def q875 : Cell := ⟨false,false,true,27,100,11,w1133,w1134⟩
def q876 : Cell := ⟨false,false,true,28,500,10,w1135,w1136⟩
def q877 : Cell := ⟨false,false,true,29,32,8,w1137,w1138⟩
def q878 : Cell := ⟨false,false,true,30,32,7,w1139,w1140⟩
def q879 : Cell := ⟨false,false,true,31,32,6,w1141,w1142⟩
def q880 : Cell := ⟨false,false,true,32,100,6,w1143,w1144⟩
def q881 : Cell := ⟨false,false,true,33,32,6,w1145,w1146⟩
def q882 : Cell := ⟨false,false,true,34,250,8,w1147,w1148⟩
def q883 : Cell := ⟨false,false,true,35,100,9,w1149,w1150⟩
def q884 : Cell := ⟨false,false,true,36,100,10,w1151,w1152⟩
def q885 : Cell := ⟨false,false,true,37,100,11,w1153,w1154⟩
def q886 : Cell := ⟨false,false,true,38,1000,12,w1155,w1156⟩
def q887 : Cell := ⟨false,false,true,39,32,12,w1157,w1158⟩
def q888 : Cell := ⟨false,false,true,40,32,13,w1159,w1160⟩
def q889 : Cell := ⟨false,false,true,41,32,28,w1161,w1162⟩
def q890 : Cell := ⟨false,false,true,42,100,28,w1163,w1164⟩
def q891 : Cell := ⟨false,false,true,43,32,27,w1165,w1166⟩
def q892 : Cell := ⟨false,false,true,44,500,27,w1167,w1168⟩
def g29 : List Cell := [q861,q862,q863,q864,q865,q866,q867,q868,q869,q870,q871,q872,q873,q874,q875,q876,q877,q878,q879,q880,q881,q882,q883,q884,q885,q886,q887,q888,q889,q890,q891,q892]
def q893 : Cell := ⟨false,false,true,45,32,26,w1169,w1170⟩
def q894 : Cell := ⟨false,false,true,46,32,26,w1171,w1172⟩
def q895 : Cell := ⟨false,true,false,12,32,91,w1173,w1174⟩
def q896 : Cell := ⟨false,true,false,13,32,98,w1175,w1176⟩
def q897 : Cell := ⟨false,true,false,14,32,105,w1177,w1178⟩
def q898 : Cell := ⟨false,true,false,15,100,101,w1179,w1180⟩
def q899 : Cell := ⟨false,true,false,16,32,105,w1181,w1182⟩
def q900 : Cell := ⟨false,true,false,17,100,116,w1183,w1184⟩
def q901 : Cell := ⟨false,true,false,18,32,132,w1185,w1186⟩
def q902 : Cell := ⟨false,true,false,19,500,195,w1187,w1188⟩
def q903 : Cell := ⟨false,true,false,20,100,227,w1189,w1190⟩
def q904 : Cell := ⟨false,true,false,21,100,239,w1191,w1192⟩
def q905 : Cell := ⟨false,true,false,22,100,82,w1193,w1194⟩
def q906 : Cell := ⟨false,true,false,23,32,80,w1195,w1196⟩
def q907 : Cell := ⟨false,true,false,24,32,82,w1197,w1198⟩
def q908 : Cell := ⟨false,true,false,25,32,86,w1199,w1200⟩
def q909 : Cell := ⟨false,true,false,26,32,90,w1201,w1202⟩
def q910 : Cell := ⟨false,true,false,27,32,94,w1203,w1204⟩
def q911 : Cell := ⟨false,true,false,28,2000,99,w1205,w1206⟩
def q912 : Cell := ⟨false,true,false,29,32,103,w1207,w1208⟩
def q913 : Cell := ⟨false,true,false,30,32,109,w1209,w1210⟩
def q914 : Cell := ⟨false,true,false,31,32,109,w1209,w1210⟩
def q915 : Cell := ⟨false,true,false,32,32,123,w1211,w1212⟩
def q916 : Cell := ⟨false,true,false,33,32,123,w1211,w1212⟩
def q917 : Cell := ⟨false,true,false,34,32,136,w1213,w1214⟩
def q918 : Cell := ⟨false,true,false,35,32,136,w1213,w1214⟩
def q919 : Cell := ⟨false,true,false,36,32,136,w1213,w1214⟩
def q920 : Cell := ⟨false,true,false,37,32,136,w1213,w1214⟩
def q921 : Cell := ⟨false,true,false,38,100,162,w1215,w1216⟩
def q922 : Cell := ⟨false,true,false,39,32,162,w1217,w1218⟩
def q923 : Cell := ⟨false,true,false,40,32,162,w1217,w1218⟩
def q924 : Cell := ⟨false,true,false,41,32,162,w1217,w1218⟩
def g30 : List Cell := [q893,q894,q895,q896,q897,q898,q899,q900,q901,q902,q903,q904,q905,q906,q907,q908,q909,q910,q911,q912,q913,q914,q915,q916,q917,q918,q919,q920,q921,q922,q923,q924]
def q925 : Cell := ⟨false,true,false,42,32,162,w1217,w1218⟩
def q926 : Cell := ⟨false,true,false,43,32,162,w1217,w1218⟩
def q927 : Cell := ⟨false,true,false,44,32,162,w1217,w1218⟩
def q928 : Cell := ⟨false,true,false,45,32,162,w1217,w1218⟩
def q929 : Cell := ⟨false,true,false,46,32,162,w1217,w1218⟩
def q930 : Cell := ⟨false,true,false,63,32,178,w1219,w1220⟩
def q931 : Cell := ⟨false,true,false,64,32,173,w1221,w1222⟩
def q932 : Cell := ⟨false,true,false,65,32,168,w1223,w1224⟩
def q933 : Cell := ⟨false,true,false,66,100,163,w1225,w1226⟩
def q934 : Cell := ⟨false,true,false,67,100,157,w1227,w1228⟩
def q935 : Cell := ⟨false,true,false,68,250,151,w1229,w1230⟩
def q936 : Cell := ⟨false,true,false,69,32,144,w1231,w1232⟩
def q937 : Cell := ⟨false,true,false,70,250,138,w1233,w1234⟩
def q938 : Cell := ⟨false,true,false,71,100,131,w1235,w1236⟩
def q939 : Cell := ⟨false,true,false,72,32,124,w1237,w1238⟩
def q940 : Cell := ⟨false,true,false,73,100,117,w1239,w1240⟩
def q941 : Cell := ⟨false,true,false,74,32,113,w1241,w1242⟩
def q942 : Cell := ⟨false,true,false,75,100,139,w1243,w1244⟩
def q943 : Cell := ⟨false,true,false,76,100,138,w1245,w1246⟩
def q944 : Cell := ⟨false,true,false,77,32,135,w1247,w1248⟩
def q945 : Cell := ⟨false,true,false,78,32,129,w1249,w1250⟩
def q946 : Cell := ⟨false,true,false,79,100,122,w1251,w1252⟩
def q947 : Cell := ⟨false,true,false,80,32,62,w1253,w1254⟩
def q948 : Cell := ⟨false,true,false,81,100,83,w1255,w1256⟩
def q949 : Cell := ⟨false,true,false,82,32,83,w1257,w1258⟩
def q950 : Cell := ⟨false,true,false,83,100,74,w1259,w1260⟩
def q951 : Cell := ⟨false,true,false,84,5000,79,w1261,w1262⟩
def q952 : Cell := ⟨false,true,false,85,100,79,w1263,w1264⟩
def q953 : Cell := ⟨false,true,false,86,32,79,w1265,w1266⟩
def q954 : Cell := ⟨false,true,false,87,32,79,w1265,w1266⟩
def q955 : Cell := ⟨false,true,false,88,32,79,w1265,w1266⟩
def q956 : Cell := ⟨false,true,false,89,32,79,w1265,w1266⟩
def g31 : List Cell := [q925,q926,q927,q928,q929,q930,q931,q932,q933,q934,q935,q936,q937,q938,q939,q940,q941,q942,q943,q944,q945,q946,q947,q948,q949,q950,q951,q952,q953,q954,q955,q956]
def q957 : Cell := ⟨false,true,true,51,100,84,w1267,w1268⟩
def q958 : Cell := ⟨true,true,false,33,32,524,w1269,w1270⟩
def q959 : Cell := ⟨true,true,false,34,32,520,w1271,w1272⟩
def q960 : Cell := ⟨true,true,false,55,32,384,w1273,w1274⟩
def q961 : Cell := ⟨true,true,false,56,32,384,w1275,w1276⟩
def q962 : Cell := ⟨true,true,false,57,32,1382,w1277,w1277⟩
def q963 : Cell := ⟨true,true,false,58,32,1380,w1278,w1278⟩
def q964 : Cell := ⟨true,true,false,59,32,1377,w1279,w1279⟩
def q965 : Cell := ⟨true,true,false,60,32,1373,w1280,w1280⟩
def q966 : Cell := ⟨true,true,false,61,32,1372,w1281,w1281⟩
def q967 : Cell := ⟨true,true,false,62,32,1038,w1282,w1282⟩
def q968 : Cell := ⟨true,true,false,63,32,1035,w1283,w1283⟩
def q969 : Cell := ⟨true,true,false,64,32,1035,w1283,w1283⟩
def q970 : Cell := ⟨true,true,false,65,32,1035,w1283,w1283⟩
def q971 : Cell := ⟨true,true,false,66,32,1035,w1283,w1283⟩
def q972 : Cell := ⟨true,true,false,67,32,1035,w1283,w1283⟩
def q973 : Cell := ⟨true,true,true,11,32,85,w1284,w1285⟩
def q974 : Cell := ⟨true,true,true,12,32,86,w1286,w1287⟩
def q975 : Cell := ⟨true,true,true,13,32,86,w1288,w1289⟩
def q976 : Cell := ⟨true,true,true,14,100,86,w1290,w1291⟩
def q977 : Cell := ⟨true,true,true,15,100,85,w1292,w1293⟩
def q978 : Cell := ⟨true,true,true,16,32,84,w1294,w1295⟩
def q979 : Cell := ⟨true,true,true,17,32,83,w1296,w1297⟩
def q980 : Cell := ⟨true,true,true,18,32,229,w1298,w1298⟩
def q981 : Cell := ⟨true,true,true,19,100,223,w1299,w1299⟩
def q982 : Cell := ⟨true,true,true,20,32,216,w1300,w1300⟩
def q983 : Cell := ⟨true,true,true,21,32,114,w1301,w1302⟩
def q984 : Cell := ⟨true,true,true,22,250,109,w1303,w1304⟩
def q985 : Cell := ⟨true,true,true,23,250,104,w1305,w1306⟩
def q986 : Cell := ⟨true,true,true,24,32,99,w1307,w1308⟩
def q987 : Cell := ⟨true,true,true,25,32,95,w1309,w1310⟩
def q988 : Cell := ⟨true,true,true,26,32,91,w1311,w1312⟩
def g32 : List Cell := [q957,q958,q959,q960,q961,q962,q963,q964,q965,q966,q967,q968,q969,q970,q971,q972,q973,q974,q975,q976,q977,q978,q979,q980,q981,q982,q983,q984,q985,q986,q987,q988]
def q989 : Cell := ⟨true,true,true,27,100,87,w1313,w1314⟩
def g33 : List Cell := [q989]
def stagefive1 : Stage := ⟨oldfive1,livefive1,g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33⟩
def endfive1 : Rows := ⟨0x0,0x0,0x0,0x0,0x0,0x0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q450_ok : cellCertified true livefive0 q450=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q451_ok : cellCertified true livefive0 q451=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q452_ok : cellCertified true livefive0 q452=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q453_ok : cellCertified true livefive0 q453=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q454_ok : cellCertified true livefive0 q454=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q455_ok : cellCertified true livefive0 q455=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q456_ok : cellCertified true livefive0 q456=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q457_ok : cellCertified true livefive0 q457=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q458_ok : cellCertified true livefive0 q458=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q459_ok : cellCertified true livefive0 q459=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q460_ok : cellCertified true livefive0 q460=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q461_ok : cellCertified true livefive0 q461=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q462_ok : cellCertified true livefive0 q462=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q463_ok : cellCertified true livefive0 q463=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q464_ok : cellCertified true livefive0 q464=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q465_ok : cellCertified true livefive0 q465=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q466_ok : cellCertified true livefive0 q466=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q467_ok : cellCertified true livefive0 q467=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q468_ok : cellCertified true livefive0 q468=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q469_ok : cellCertified true livefive0 q469=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q470_ok : cellCertified true livefive0 q470=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q471_ok : cellCertified true livefive0 q471=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q472_ok : cellCertified true livefive0 q472=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q473_ok : cellCertified true livefive0 q473=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q474_ok : cellCertified true livefive0 q474=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q475_ok : cellCertified true livefive0 q475=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q476_ok : cellCertified true livefive0 q476=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q477_ok : cellCertified true livefive0 q477=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q478_ok : cellCertified true livefive0 q478=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q479_ok : cellCertified true livefive0 q479=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q480_ok : cellCertified true livefive0 q480=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q481_ok : cellCertified true livefive0 q481=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g16_ok : g16.all (cellCertified true livefive0)=true := by
  simp only [g16,List.all_cons,List.all_nil,Bool.true_and,q450_ok,q451_ok,q452_ok,q453_ok,q454_ok,q455_ok,q456_ok,q457_ok,q458_ok,q459_ok,q460_ok,q461_ok,q462_ok,q463_ok,q464_ok,q465_ok,q466_ok,q467_ok,q468_ok,q469_ok,q470_ok,q471_ok,q472_ok,q473_ok,q474_ok,q475_ok,q476_ok,q477_ok,q478_ok,q479_ok,q480_ok,q481_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q482_ok : cellCertified true livefive0 q482=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q483_ok : cellCertified true livefive0 q483=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q484_ok : cellCertified true livefive0 q484=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q485_ok : cellCertified true livefive0 q485=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q486_ok : cellCertified true livefive0 q486=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q487_ok : cellCertified true livefive0 q487=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q488_ok : cellCertified true livefive0 q488=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q489_ok : cellCertified true livefive0 q489=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q490_ok : cellCertified true livefive0 q490=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q491_ok : cellCertified true livefive0 q491=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q492_ok : cellCertified true livefive0 q492=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q493_ok : cellCertified true livefive0 q493=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q494_ok : cellCertified true livefive0 q494=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q495_ok : cellCertified true livefive0 q495=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q496_ok : cellCertified true livefive0 q496=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q497_ok : cellCertified true livefive0 q497=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q498_ok : cellCertified true livefive0 q498=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q499_ok : cellCertified true livefive0 q499=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q500_ok : cellCertified true livefive0 q500=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q501_ok : cellCertified true livefive0 q501=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q502_ok : cellCertified true livefive0 q502=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q503_ok : cellCertified true livefive0 q503=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q504_ok : cellCertified true livefive0 q504=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q505_ok : cellCertified true livefive0 q505=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q506_ok : cellCertified true livefive0 q506=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q507_ok : cellCertified true livefive0 q507=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q508_ok : cellCertified true livefive0 q508=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q509_ok : cellCertified true livefive0 q509=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q510_ok : cellCertified true livefive0 q510=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q511_ok : cellCertified true livefive0 q511=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q512_ok : cellCertified true livefive0 q512=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q513_ok : cellCertified true livefive0 q513=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g17_ok : g17.all (cellCertified true livefive0)=true := by
  simp only [g17,List.all_cons,List.all_nil,Bool.true_and,q482_ok,q483_ok,q484_ok,q485_ok,q486_ok,q487_ok,q488_ok,q489_ok,q490_ok,q491_ok,q492_ok,q493_ok,q494_ok,q495_ok,q496_ok,q497_ok,q498_ok,q499_ok,q500_ok,q501_ok,q502_ok,q503_ok,q504_ok,q505_ok,q506_ok,q507_ok,q508_ok,q509_ok,q510_ok,q511_ok,q512_ok,q513_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q514_ok : cellCertified true livefive0 q514=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q515_ok : cellCertified true livefive0 q515=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q516_ok : cellCertified true livefive0 q516=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q517_ok : cellCertified true livefive0 q517=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q518_ok : cellCertified true livefive0 q518=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q519_ok : cellCertified true livefive0 q519=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q520_ok : cellCertified true livefive0 q520=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q521_ok : cellCertified true livefive0 q521=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q522_ok : cellCertified true livefive0 q522=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q523_ok : cellCertified true livefive0 q523=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q524_ok : cellCertified true livefive0 q524=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q525_ok : cellCertified true livefive0 q525=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q526_ok : cellCertified true livefive0 q526=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q527_ok : cellCertified true livefive0 q527=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q528_ok : cellCertified true livefive0 q528=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q529_ok : cellCertified true livefive0 q529=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q530_ok : cellCertified true livefive0 q530=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q531_ok : cellCertified true livefive0 q531=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q532_ok : cellCertified true livefive0 q532=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q533_ok : cellCertified true livefive0 q533=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q534_ok : cellCertified true livefive0 q534=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q535_ok : cellCertified true livefive0 q535=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q536_ok : cellCertified true livefive0 q536=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q537_ok : cellCertified true livefive0 q537=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q538_ok : cellCertified true livefive0 q538=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q539_ok : cellCertified true livefive0 q539=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q540_ok : cellCertified true livefive0 q540=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q541_ok : cellCertified true livefive0 q541=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q542_ok : cellCertified true livefive0 q542=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q543_ok : cellCertified true livefive0 q543=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q544_ok : cellCertified true livefive0 q544=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q545_ok : cellCertified true livefive0 q545=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g18_ok : g18.all (cellCertified true livefive0)=true := by
  simp only [g18,List.all_cons,List.all_nil,Bool.true_and,q514_ok,q515_ok,q516_ok,q517_ok,q518_ok,q519_ok,q520_ok,q521_ok,q522_ok,q523_ok,q524_ok,q525_ok,q526_ok,q527_ok,q528_ok,q529_ok,q530_ok,q531_ok,q532_ok,q533_ok,q534_ok,q535_ok,q536_ok,q537_ok,q538_ok,q539_ok,q540_ok,q541_ok,q542_ok,q543_ok,q544_ok,q545_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q546_ok : cellCertified true livefive0 q546=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q547_ok : cellCertified true livefive0 q547=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q548_ok : cellCertified true livefive0 q548=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q549_ok : cellCertified true livefive0 q549=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q550_ok : cellCertified true livefive0 q550=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q551_ok : cellCertified true livefive0 q551=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q552_ok : cellCertified true livefive0 q552=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q553_ok : cellCertified true livefive0 q553=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q554_ok : cellCertified true livefive0 q554=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q555_ok : cellCertified true livefive0 q555=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q556_ok : cellCertified true livefive0 q556=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q557_ok : cellCertified true livefive0 q557=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q558_ok : cellCertified true livefive0 q558=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q559_ok : cellCertified true livefive0 q559=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q560_ok : cellCertified true livefive0 q560=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q561_ok : cellCertified true livefive0 q561=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q562_ok : cellCertified true livefive0 q562=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q563_ok : cellCertified true livefive0 q563=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q564_ok : cellCertified true livefive0 q564=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q565_ok : cellCertified true livefive0 q565=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q566_ok : cellCertified true livefive0 q566=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q567_ok : cellCertified true livefive0 q567=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q568_ok : cellCertified true livefive0 q568=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q569_ok : cellCertified true livefive0 q569=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q570_ok : cellCertified true livefive0 q570=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q571_ok : cellCertified true livefive0 q571=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q572_ok : cellCertified true livefive0 q572=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q573_ok : cellCertified true livefive0 q573=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q574_ok : cellCertified true livefive0 q574=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q575_ok : cellCertified true livefive0 q575=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q576_ok : cellCertified true livefive0 q576=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q577_ok : cellCertified true livefive0 q577=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g19_ok : g19.all (cellCertified true livefive0)=true := by
  simp only [g19,List.all_cons,List.all_nil,Bool.true_and,q546_ok,q547_ok,q548_ok,q549_ok,q550_ok,q551_ok,q552_ok,q553_ok,q554_ok,q555_ok,q556_ok,q557_ok,q558_ok,q559_ok,q560_ok,q561_ok,q562_ok,q563_ok,q564_ok,q565_ok,q566_ok,q567_ok,q568_ok,q569_ok,q570_ok,q571_ok,q572_ok,q573_ok,q574_ok,q575_ok,q576_ok,q577_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q578_ok : cellCertified true livefive0 q578=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q579_ok : cellCertified true livefive0 q579=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q580_ok : cellCertified true livefive0 q580=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q581_ok : cellCertified true livefive0 q581=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q582_ok : cellCertified true livefive0 q582=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q583_ok : cellCertified true livefive0 q583=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q584_ok : cellCertified true livefive0 q584=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q585_ok : cellCertified true livefive0 q585=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q586_ok : cellCertified true livefive0 q586=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q587_ok : cellCertified true livefive0 q587=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q588_ok : cellCertified true livefive0 q588=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q589_ok : cellCertified true livefive0 q589=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q590_ok : cellCertified true livefive0 q590=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q591_ok : cellCertified true livefive0 q591=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q592_ok : cellCertified true livefive0 q592=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q593_ok : cellCertified true livefive0 q593=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q594_ok : cellCertified true livefive0 q594=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q595_ok : cellCertified true livefive0 q595=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q596_ok : cellCertified true livefive0 q596=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q597_ok : cellCertified true livefive0 q597=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q598_ok : cellCertified true livefive0 q598=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q599_ok : cellCertified true livefive0 q599=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q600_ok : cellCertified true livefive0 q600=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q601_ok : cellCertified true livefive0 q601=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q602_ok : cellCertified true livefive0 q602=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q603_ok : cellCertified true livefive0 q603=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q604_ok : cellCertified true livefive0 q604=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q605_ok : cellCertified true livefive0 q605=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q606_ok : cellCertified true livefive0 q606=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q607_ok : cellCertified true livefive0 q607=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q608_ok : cellCertified true livefive0 q608=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q609_ok : cellCertified true livefive0 q609=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g20_ok : g20.all (cellCertified true livefive0)=true := by
  simp only [g20,List.all_cons,List.all_nil,Bool.true_and,q578_ok,q579_ok,q580_ok,q581_ok,q582_ok,q583_ok,q584_ok,q585_ok,q586_ok,q587_ok,q588_ok,q589_ok,q590_ok,q591_ok,q592_ok,q593_ok,q594_ok,q595_ok,q596_ok,q597_ok,q598_ok,q599_ok,q600_ok,q601_ok,q602_ok,q603_ok,q604_ok,q605_ok,q606_ok,q607_ok,q608_ok,q609_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q610_ok : cellCertified true livefive0 q610=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q611_ok : cellCertified true livefive0 q611=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q612_ok : cellCertified true livefive0 q612=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q613_ok : cellCertified true livefive0 q613=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q614_ok : cellCertified true livefive0 q614=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q615_ok : cellCertified true livefive0 q615=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q616_ok : cellCertified true livefive0 q616=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q617_ok : cellCertified true livefive0 q617=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q618_ok : cellCertified true livefive0 q618=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q619_ok : cellCertified true livefive0 q619=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q620_ok : cellCertified true livefive0 q620=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q621_ok : cellCertified true livefive0 q621=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q622_ok : cellCertified true livefive0 q622=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q623_ok : cellCertified true livefive0 q623=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q624_ok : cellCertified true livefive0 q624=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q625_ok : cellCertified true livefive0 q625=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q626_ok : cellCertified true livefive0 q626=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q627_ok : cellCertified true livefive0 q627=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q628_ok : cellCertified true livefive0 q628=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q629_ok : cellCertified true livefive0 q629=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q630_ok : cellCertified true livefive0 q630=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q631_ok : cellCertified true livefive0 q631=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q632_ok : cellCertified true livefive0 q632=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q633_ok : cellCertified true livefive0 q633=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q634_ok : cellCertified true livefive0 q634=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q635_ok : cellCertified true livefive0 q635=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q636_ok : cellCertified true livefive0 q636=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q637_ok : cellCertified true livefive0 q637=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q638_ok : cellCertified true livefive0 q638=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q639_ok : cellCertified true livefive0 q639=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q640_ok : cellCertified true livefive0 q640=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q641_ok : cellCertified true livefive0 q641=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g21_ok : g21.all (cellCertified true livefive0)=true := by
  simp only [g21,List.all_cons,List.all_nil,Bool.true_and,q610_ok,q611_ok,q612_ok,q613_ok,q614_ok,q615_ok,q616_ok,q617_ok,q618_ok,q619_ok,q620_ok,q621_ok,q622_ok,q623_ok,q624_ok,q625_ok,q626_ok,q627_ok,q628_ok,q629_ok,q630_ok,q631_ok,q632_ok,q633_ok,q634_ok,q635_ok,q636_ok,q637_ok,q638_ok,q639_ok,q640_ok,q641_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q642_ok : cellCertified true livefive0 q642=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q643_ok : cellCertified true livefive0 q643=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q644_ok : cellCertified true livefive0 q644=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q645_ok : cellCertified true livefive0 q645=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q646_ok : cellCertified true livefive0 q646=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q647_ok : cellCertified true livefive0 q647=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q648_ok : cellCertified true livefive0 q648=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q649_ok : cellCertified true livefive0 q649=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q650_ok : cellCertified true livefive0 q650=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q651_ok : cellCertified true livefive0 q651=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q652_ok : cellCertified true livefive0 q652=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q653_ok : cellCertified true livefive0 q653=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q654_ok : cellCertified true livefive0 q654=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q655_ok : cellCertified true livefive0 q655=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q656_ok : cellCertified true livefive0 q656=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q657_ok : cellCertified true livefive0 q657=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q658_ok : cellCertified true livefive0 q658=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q659_ok : cellCertified true livefive0 q659=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q660_ok : cellCertified true livefive0 q660=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q661_ok : cellCertified true livefive0 q661=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q662_ok : cellCertified true livefive0 q662=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q663_ok : cellCertified true livefive0 q663=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q664_ok : cellCertified true livefive0 q664=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q665_ok : cellCertified true livefive0 q665=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q666_ok : cellCertified true livefive0 q666=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q667_ok : cellCertified true livefive0 q667=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q668_ok : cellCertified true livefive0 q668=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q669_ok : cellCertified true livefive0 q669=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q670_ok : cellCertified true livefive0 q670=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q671_ok : cellCertified true livefive0 q671=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q672_ok : cellCertified true livefive0 q672=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q673_ok : cellCertified true livefive0 q673=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g22_ok : g22.all (cellCertified true livefive0)=true := by
  simp only [g22,List.all_cons,List.all_nil,Bool.true_and,q642_ok,q643_ok,q644_ok,q645_ok,q646_ok,q647_ok,q648_ok,q649_ok,q650_ok,q651_ok,q652_ok,q653_ok,q654_ok,q655_ok,q656_ok,q657_ok,q658_ok,q659_ok,q660_ok,q661_ok,q662_ok,q663_ok,q664_ok,q665_ok,q666_ok,q667_ok,q668_ok,q669_ok,q670_ok,q671_ok,q672_ok,q673_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q674_ok : cellCertified true livefive0 q674=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q675_ok : cellCertified true livefive0 q675=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q676_ok : cellCertified true livefive0 q676=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q677_ok : cellCertified true livefive0 q677=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q678_ok : cellCertified true livefive0 q678=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q679_ok : cellCertified true livefive0 q679=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q680_ok : cellCertified true livefive0 q680=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q681_ok : cellCertified true livefive0 q681=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q682_ok : cellCertified true livefive0 q682=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q683_ok : cellCertified true livefive0 q683=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q684_ok : cellCertified true livefive0 q684=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q685_ok : cellCertified true livefive0 q685=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q686_ok : cellCertified true livefive0 q686=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q687_ok : cellCertified true livefive0 q687=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q688_ok : cellCertified true livefive0 q688=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q689_ok : cellCertified true livefive0 q689=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q690_ok : cellCertified true livefive0 q690=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q691_ok : cellCertified true livefive0 q691=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q692_ok : cellCertified true livefive0 q692=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q693_ok : cellCertified true livefive0 q693=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q694_ok : cellCertified true livefive0 q694=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q695_ok : cellCertified true livefive0 q695=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q696_ok : cellCertified true livefive0 q696=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q697_ok : cellCertified true livefive0 q697=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q698_ok : cellCertified true livefive0 q698=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q699_ok : cellCertified true livefive0 q699=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q700_ok : cellCertified true livefive0 q700=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q701_ok : cellCertified true livefive0 q701=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q702_ok : cellCertified true livefive0 q702=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q703_ok : cellCertified true livefive0 q703=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q704_ok : cellCertified true livefive0 q704=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q705_ok : cellCertified true livefive0 q705=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g23_ok : g23.all (cellCertified true livefive0)=true := by
  simp only [g23,List.all_cons,List.all_nil,Bool.true_and,q674_ok,q675_ok,q676_ok,q677_ok,q678_ok,q679_ok,q680_ok,q681_ok,q682_ok,q683_ok,q684_ok,q685_ok,q686_ok,q687_ok,q688_ok,q689_ok,q690_ok,q691_ok,q692_ok,q693_ok,q694_ok,q695_ok,q696_ok,q697_ok,q698_ok,q699_ok,q700_ok,q701_ok,q702_ok,q703_ok,q704_ok,q705_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q706_ok : cellCertified true livefive0 q706=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q707_ok : cellCertified true livefive0 q707=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q708_ok : cellCertified true livefive0 q708=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q709_ok : cellCertified true livefive0 q709=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q710_ok : cellCertified true livefive0 q710=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q711_ok : cellCertified true livefive0 q711=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q712_ok : cellCertified true livefive0 q712=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q713_ok : cellCertified true livefive0 q713=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q714_ok : cellCertified true livefive0 q714=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q715_ok : cellCertified true livefive0 q715=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q716_ok : cellCertified true livefive0 q716=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q717_ok : cellCertified true livefive0 q717=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q718_ok : cellCertified true livefive0 q718=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q719_ok : cellCertified true livefive0 q719=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q720_ok : cellCertified true livefive0 q720=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q721_ok : cellCertified true livefive0 q721=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q722_ok : cellCertified true livefive0 q722=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q723_ok : cellCertified true livefive0 q723=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q724_ok : cellCertified true livefive0 q724=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q725_ok : cellCertified true livefive0 q725=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q726_ok : cellCertified true livefive0 q726=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q727_ok : cellCertified true livefive0 q727=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q728_ok : cellCertified true livefive0 q728=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q729_ok : cellCertified true livefive0 q729=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q730_ok : cellCertified true livefive0 q730=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q731_ok : cellCertified true livefive0 q731=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q732_ok : cellCertified true livefive0 q732=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q733_ok : cellCertified true livefive0 q733=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q734_ok : cellCertified true livefive0 q734=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q735_ok : cellCertified true livefive0 q735=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q736_ok : cellCertified true livefive0 q736=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q737_ok : cellCertified true livefive0 q737=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g24_ok : g24.all (cellCertified true livefive0)=true := by
  simp only [g24,List.all_cons,List.all_nil,Bool.true_and,q706_ok,q707_ok,q708_ok,q709_ok,q710_ok,q711_ok,q712_ok,q713_ok,q714_ok,q715_ok,q716_ok,q717_ok,q718_ok,q719_ok,q720_ok,q721_ok,q722_ok,q723_ok,q724_ok,q725_ok,q726_ok,q727_ok,q728_ok,q729_ok,q730_ok,q731_ok,q732_ok,q733_ok,q734_ok,q735_ok,q736_ok,q737_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q738_ok : cellCertified true livefive0 q738=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q739_ok : cellCertified true livefive0 q739=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q740_ok : cellCertified true livefive0 q740=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q741_ok : cellCertified true livefive0 q741=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q742_ok : cellCertified true livefive0 q742=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q743_ok : cellCertified true livefive0 q743=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q744_ok : cellCertified true livefive0 q744=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q745_ok : cellCertified true livefive0 q745=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q746_ok : cellCertified true livefive0 q746=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q747_ok : cellCertified true livefive0 q747=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q748_ok : cellCertified true livefive0 q748=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q749_ok : cellCertified true livefive0 q749=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q750_ok : cellCertified true livefive0 q750=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q751_ok : cellCertified true livefive0 q751=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q752_ok : cellCertified true livefive0 q752=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q753_ok : cellCertified true livefive0 q753=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q754_ok : cellCertified true livefive0 q754=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q755_ok : cellCertified true livefive0 q755=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q756_ok : cellCertified true livefive0 q756=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q757_ok : cellCertified true livefive0 q757=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q758_ok : cellCertified true livefive0 q758=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q759_ok : cellCertified true livefive0 q759=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q760_ok : cellCertified true livefive0 q760=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q761_ok : cellCertified true livefive0 q761=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q762_ok : cellCertified true livefive0 q762=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q763_ok : cellCertified true livefive0 q763=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q764_ok : cellCertified true livefive0 q764=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g25_ok : g25.all (cellCertified true livefive0)=true := by
  simp only [g25,List.all_cons,List.all_nil,Bool.true_and,q738_ok,q739_ok,q740_ok,q741_ok,q742_ok,q743_ok,q744_ok,q745_ok,q746_ok,q747_ok,q748_ok,q749_ok,q750_ok,q751_ok,q752_ok,q753_ok,q754_ok,q755_ok,q756_ok,q757_ok,q758_ok,q759_ok,q760_ok,q761_ok,q762_ok,q763_ok,q764_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q765_ok : cellCertified true livefive1 q765=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q766_ok : cellCertified true livefive1 q766=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q767_ok : cellCertified true livefive1 q767=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q768_ok : cellCertified true livefive1 q768=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q769_ok : cellCertified true livefive1 q769=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q770_ok : cellCertified true livefive1 q770=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q771_ok : cellCertified true livefive1 q771=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q772_ok : cellCertified true livefive1 q772=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q773_ok : cellCertified true livefive1 q773=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q774_ok : cellCertified true livefive1 q774=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q775_ok : cellCertified true livefive1 q775=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q776_ok : cellCertified true livefive1 q776=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q777_ok : cellCertified true livefive1 q777=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q778_ok : cellCertified true livefive1 q778=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q779_ok : cellCertified true livefive1 q779=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q780_ok : cellCertified true livefive1 q780=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q781_ok : cellCertified true livefive1 q781=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q782_ok : cellCertified true livefive1 q782=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q783_ok : cellCertified true livefive1 q783=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q784_ok : cellCertified true livefive1 q784=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q785_ok : cellCertified true livefive1 q785=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q786_ok : cellCertified true livefive1 q786=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q787_ok : cellCertified true livefive1 q787=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q788_ok : cellCertified true livefive1 q788=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q789_ok : cellCertified true livefive1 q789=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q790_ok : cellCertified true livefive1 q790=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q791_ok : cellCertified true livefive1 q791=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q792_ok : cellCertified true livefive1 q792=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q793_ok : cellCertified true livefive1 q793=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q794_ok : cellCertified true livefive1 q794=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q795_ok : cellCertified true livefive1 q795=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q796_ok : cellCertified true livefive1 q796=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g26_ok : g26.all (cellCertified true livefive1)=true := by
  simp only [g26,List.all_cons,List.all_nil,Bool.true_and,q765_ok,q766_ok,q767_ok,q768_ok,q769_ok,q770_ok,q771_ok,q772_ok,q773_ok,q774_ok,q775_ok,q776_ok,q777_ok,q778_ok,q779_ok,q780_ok,q781_ok,q782_ok,q783_ok,q784_ok,q785_ok,q786_ok,q787_ok,q788_ok,q789_ok,q790_ok,q791_ok,q792_ok,q793_ok,q794_ok,q795_ok,q796_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q797_ok : cellCertified true livefive1 q797=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q798_ok : cellCertified true livefive1 q798=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q799_ok : cellCertified true livefive1 q799=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q800_ok : cellCertified true livefive1 q800=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q801_ok : cellCertified true livefive1 q801=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q802_ok : cellCertified true livefive1 q802=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q803_ok : cellCertified true livefive1 q803=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q804_ok : cellCertified true livefive1 q804=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q805_ok : cellCertified true livefive1 q805=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q806_ok : cellCertified true livefive1 q806=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q807_ok : cellCertified true livefive1 q807=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q808_ok : cellCertified true livefive1 q808=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q809_ok : cellCertified true livefive1 q809=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q810_ok : cellCertified true livefive1 q810=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q811_ok : cellCertified true livefive1 q811=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q812_ok : cellCertified true livefive1 q812=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q813_ok : cellCertified true livefive1 q813=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q814_ok : cellCertified true livefive1 q814=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q815_ok : cellCertified true livefive1 q815=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q816_ok : cellCertified true livefive1 q816=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q817_ok : cellCertified true livefive1 q817=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q818_ok : cellCertified true livefive1 q818=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q819_ok : cellCertified true livefive1 q819=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q820_ok : cellCertified true livefive1 q820=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q821_ok : cellCertified true livefive1 q821=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q822_ok : cellCertified true livefive1 q822=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q823_ok : cellCertified true livefive1 q823=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q824_ok : cellCertified true livefive1 q824=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q825_ok : cellCertified true livefive1 q825=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q826_ok : cellCertified true livefive1 q826=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q827_ok : cellCertified true livefive1 q827=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q828_ok : cellCertified true livefive1 q828=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g27_ok : g27.all (cellCertified true livefive1)=true := by
  simp only [g27,List.all_cons,List.all_nil,Bool.true_and,q797_ok,q798_ok,q799_ok,q800_ok,q801_ok,q802_ok,q803_ok,q804_ok,q805_ok,q806_ok,q807_ok,q808_ok,q809_ok,q810_ok,q811_ok,q812_ok,q813_ok,q814_ok,q815_ok,q816_ok,q817_ok,q818_ok,q819_ok,q820_ok,q821_ok,q822_ok,q823_ok,q824_ok,q825_ok,q826_ok,q827_ok,q828_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q829_ok : cellCertified true livefive1 q829=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q830_ok : cellCertified true livefive1 q830=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q831_ok : cellCertified true livefive1 q831=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q832_ok : cellCertified true livefive1 q832=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q833_ok : cellCertified true livefive1 q833=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q834_ok : cellCertified true livefive1 q834=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q835_ok : cellCertified true livefive1 q835=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q836_ok : cellCertified true livefive1 q836=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q837_ok : cellCertified true livefive1 q837=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q838_ok : cellCertified true livefive1 q838=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q839_ok : cellCertified true livefive1 q839=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q840_ok : cellCertified true livefive1 q840=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q841_ok : cellCertified true livefive1 q841=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q842_ok : cellCertified true livefive1 q842=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q843_ok : cellCertified true livefive1 q843=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q844_ok : cellCertified true livefive1 q844=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q845_ok : cellCertified true livefive1 q845=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q846_ok : cellCertified true livefive1 q846=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q847_ok : cellCertified true livefive1 q847=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q848_ok : cellCertified true livefive1 q848=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q849_ok : cellCertified true livefive1 q849=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q850_ok : cellCertified true livefive1 q850=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q851_ok : cellCertified true livefive1 q851=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q852_ok : cellCertified true livefive1 q852=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q853_ok : cellCertified true livefive1 q853=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q854_ok : cellCertified true livefive1 q854=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q855_ok : cellCertified true livefive1 q855=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q856_ok : cellCertified true livefive1 q856=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q857_ok : cellCertified true livefive1 q857=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q858_ok : cellCertified true livefive1 q858=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q859_ok : cellCertified true livefive1 q859=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q860_ok : cellCertified true livefive1 q860=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g28_ok : g28.all (cellCertified true livefive1)=true := by
  simp only [g28,List.all_cons,List.all_nil,Bool.true_and,q829_ok,q830_ok,q831_ok,q832_ok,q833_ok,q834_ok,q835_ok,q836_ok,q837_ok,q838_ok,q839_ok,q840_ok,q841_ok,q842_ok,q843_ok,q844_ok,q845_ok,q846_ok,q847_ok,q848_ok,q849_ok,q850_ok,q851_ok,q852_ok,q853_ok,q854_ok,q855_ok,q856_ok,q857_ok,q858_ok,q859_ok,q860_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q861_ok : cellCertified true livefive1 q861=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q862_ok : cellCertified true livefive1 q862=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q863_ok : cellCertified true livefive1 q863=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q864_ok : cellCertified true livefive1 q864=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q865_ok : cellCertified true livefive1 q865=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q866_ok : cellCertified true livefive1 q866=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q867_ok : cellCertified true livefive1 q867=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q868_ok : cellCertified true livefive1 q868=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q869_ok : cellCertified true livefive1 q869=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q870_ok : cellCertified true livefive1 q870=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q871_ok : cellCertified true livefive1 q871=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q872_ok : cellCertified true livefive1 q872=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q873_ok : cellCertified true livefive1 q873=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q874_ok : cellCertified true livefive1 q874=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q875_ok : cellCertified true livefive1 q875=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q876_ok : cellCertified true livefive1 q876=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q877_ok : cellCertified true livefive1 q877=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q878_ok : cellCertified true livefive1 q878=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q879_ok : cellCertified true livefive1 q879=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q880_ok : cellCertified true livefive1 q880=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q881_ok : cellCertified true livefive1 q881=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q882_ok : cellCertified true livefive1 q882=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q883_ok : cellCertified true livefive1 q883=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q884_ok : cellCertified true livefive1 q884=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q885_ok : cellCertified true livefive1 q885=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q886_ok : cellCertified true livefive1 q886=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q887_ok : cellCertified true livefive1 q887=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q888_ok : cellCertified true livefive1 q888=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q889_ok : cellCertified true livefive1 q889=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q890_ok : cellCertified true livefive1 q890=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q891_ok : cellCertified true livefive1 q891=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q892_ok : cellCertified true livefive1 q892=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g29_ok : g29.all (cellCertified true livefive1)=true := by
  simp only [g29,List.all_cons,List.all_nil,Bool.true_and,q861_ok,q862_ok,q863_ok,q864_ok,q865_ok,q866_ok,q867_ok,q868_ok,q869_ok,q870_ok,q871_ok,q872_ok,q873_ok,q874_ok,q875_ok,q876_ok,q877_ok,q878_ok,q879_ok,q880_ok,q881_ok,q882_ok,q883_ok,q884_ok,q885_ok,q886_ok,q887_ok,q888_ok,q889_ok,q890_ok,q891_ok,q892_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q893_ok : cellCertified true livefive1 q893=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q894_ok : cellCertified true livefive1 q894=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q895_ok : cellCertified true livefive1 q895=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q896_ok : cellCertified true livefive1 q896=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q897_ok : cellCertified true livefive1 q897=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q898_ok : cellCertified true livefive1 q898=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q899_ok : cellCertified true livefive1 q899=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q900_ok : cellCertified true livefive1 q900=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q901_ok : cellCertified true livefive1 q901=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q902_ok : cellCertified true livefive1 q902=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q903_ok : cellCertified true livefive1 q903=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q904_ok : cellCertified true livefive1 q904=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q905_ok : cellCertified true livefive1 q905=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q906_ok : cellCertified true livefive1 q906=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q907_ok : cellCertified true livefive1 q907=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q908_ok : cellCertified true livefive1 q908=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q909_ok : cellCertified true livefive1 q909=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q910_ok : cellCertified true livefive1 q910=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q911_ok : cellCertified true livefive1 q911=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q912_ok : cellCertified true livefive1 q912=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q913_ok : cellCertified true livefive1 q913=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q914_ok : cellCertified true livefive1 q914=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q915_ok : cellCertified true livefive1 q915=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q916_ok : cellCertified true livefive1 q916=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q917_ok : cellCertified true livefive1 q917=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q918_ok : cellCertified true livefive1 q918=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q919_ok : cellCertified true livefive1 q919=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q920_ok : cellCertified true livefive1 q920=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q921_ok : cellCertified true livefive1 q921=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q922_ok : cellCertified true livefive1 q922=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q923_ok : cellCertified true livefive1 q923=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q924_ok : cellCertified true livefive1 q924=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g30_ok : g30.all (cellCertified true livefive1)=true := by
  simp only [g30,List.all_cons,List.all_nil,Bool.true_and,q893_ok,q894_ok,q895_ok,q896_ok,q897_ok,q898_ok,q899_ok,q900_ok,q901_ok,q902_ok,q903_ok,q904_ok,q905_ok,q906_ok,q907_ok,q908_ok,q909_ok,q910_ok,q911_ok,q912_ok,q913_ok,q914_ok,q915_ok,q916_ok,q917_ok,q918_ok,q919_ok,q920_ok,q921_ok,q922_ok,q923_ok,q924_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q925_ok : cellCertified true livefive1 q925=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q926_ok : cellCertified true livefive1 q926=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q927_ok : cellCertified true livefive1 q927=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q928_ok : cellCertified true livefive1 q928=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q929_ok : cellCertified true livefive1 q929=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q930_ok : cellCertified true livefive1 q930=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q931_ok : cellCertified true livefive1 q931=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q932_ok : cellCertified true livefive1 q932=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q933_ok : cellCertified true livefive1 q933=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q934_ok : cellCertified true livefive1 q934=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q935_ok : cellCertified true livefive1 q935=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q936_ok : cellCertified true livefive1 q936=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q937_ok : cellCertified true livefive1 q937=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q938_ok : cellCertified true livefive1 q938=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q939_ok : cellCertified true livefive1 q939=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q940_ok : cellCertified true livefive1 q940=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q941_ok : cellCertified true livefive1 q941=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q942_ok : cellCertified true livefive1 q942=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q943_ok : cellCertified true livefive1 q943=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q944_ok : cellCertified true livefive1 q944=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q945_ok : cellCertified true livefive1 q945=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q946_ok : cellCertified true livefive1 q946=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q947_ok : cellCertified true livefive1 q947=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q948_ok : cellCertified true livefive1 q948=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q949_ok : cellCertified true livefive1 q949=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q950_ok : cellCertified true livefive1 q950=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q951_ok : cellCertified true livefive1 q951=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q952_ok : cellCertified true livefive1 q952=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q953_ok : cellCertified true livefive1 q953=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q954_ok : cellCertified true livefive1 q954=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q955_ok : cellCertified true livefive1 q955=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q956_ok : cellCertified true livefive1 q956=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g31_ok : g31.all (cellCertified true livefive1)=true := by
  simp only [g31,List.all_cons,List.all_nil,Bool.true_and,q925_ok,q926_ok,q927_ok,q928_ok,q929_ok,q930_ok,q931_ok,q932_ok,q933_ok,q934_ok,q935_ok,q936_ok,q937_ok,q938_ok,q939_ok,q940_ok,q941_ok,q942_ok,q943_ok,q944_ok,q945_ok,q946_ok,q947_ok,q948_ok,q949_ok,q950_ok,q951_ok,q952_ok,q953_ok,q954_ok,q955_ok,q956_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q957_ok : cellCertified true livefive1 q957=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q958_ok : cellCertified true livefive1 q958=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q959_ok : cellCertified true livefive1 q959=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q960_ok : cellCertified true livefive1 q960=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q961_ok : cellCertified true livefive1 q961=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q962_ok : cellCertified true livefive1 q962=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q963_ok : cellCertified true livefive1 q963=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q964_ok : cellCertified true livefive1 q964=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q965_ok : cellCertified true livefive1 q965=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q966_ok : cellCertified true livefive1 q966=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q967_ok : cellCertified true livefive1 q967=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q968_ok : cellCertified true livefive1 q968=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q969_ok : cellCertified true livefive1 q969=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q970_ok : cellCertified true livefive1 q970=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q971_ok : cellCertified true livefive1 q971=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q972_ok : cellCertified true livefive1 q972=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q973_ok : cellCertified true livefive1 q973=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q974_ok : cellCertified true livefive1 q974=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q975_ok : cellCertified true livefive1 q975=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q976_ok : cellCertified true livefive1 q976=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q977_ok : cellCertified true livefive1 q977=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q978_ok : cellCertified true livefive1 q978=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q979_ok : cellCertified true livefive1 q979=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q980_ok : cellCertified true livefive1 q980=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q981_ok : cellCertified true livefive1 q981=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q982_ok : cellCertified true livefive1 q982=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q983_ok : cellCertified true livefive1 q983=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q984_ok : cellCertified true livefive1 q984=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q985_ok : cellCertified true livefive1 q985=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q986_ok : cellCertified true livefive1 q986=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q987_ok : cellCertified true livefive1 q987=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem q988_ok : cellCertified true livefive1 q988=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g32_ok : g32.all (cellCertified true livefive1)=true := by
  simp only [g32,List.all_cons,List.all_nil,Bool.true_and,q957_ok,q958_ok,q959_ok,q960_ok,q961_ok,q962_ok,q963_ok,q964_ok,q965_ok,q966_ok,q967_ok,q968_ok,q969_ok,q970_ok,q971_ok,q972_ok,q973_ok,q974_ok,q975_ok,q976_ok,q977_ok,q978_ok,q979_ok,q980_ok,q981_ok,q982_ok,q983_ok,q984_ok,q985_ok,q986_ok,q987_ok,q988_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
def q989_ok : cellCertified true livefive1 q989=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem g33_ok : g33.all (cellCertified true livefive1)=true := by
  simp only [g33,List.all_cons,List.all_nil,Bool.true_and,q989_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covfive0000 : (List.range 90).all (coveredCell true stagefive0 endfive0 false false false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covfive0001 : (List.range 90).all (coveredCell true stagefive0 endfive0 false false true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covfive0010 : (List.range 90).all (coveredCell true stagefive0 endfive0 false true false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def covfive0011 : (List.range 90).all (coveredCell true stagefive0 endfive0 false true true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covfive0100 : (List.range 90).all (coveredCell true stagefive0 endfive0 true false false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covfive0101 : (List.range 90).all (coveredCell true stagefive0 endfive0 true false true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covfive0110 : (List.range 90).all (coveredCell true stagefive0 endfive0 true true false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def covfive0111 : (List.range 90).all (coveredCell true stagefive0 endfive0 true true true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem coveredfive0 : coversStep true stagefive0 endfive0=true := by
  simp only [coversStep,sides,List.all_cons,List.all_nil,Sphere4SmallTable.radius,Bool.true_and,Bool.and_true,↓reduceIte,Bool.false_eq_true,covfive0000,covfive0001,covfive0010,covfive0011,covfive0100,covfive0101,covfive0110,covfive0111]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covfive1000 : (List.range 90).all (coveredCell true stagefive1 endfive1 false false false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covfive1001 : (List.range 90).all (coveredCell true stagefive1 endfive1 false false true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covfive1010 : (List.range 90).all (coveredCell true stagefive1 endfive1 false true false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def covfive1011 : (List.range 90).all (coveredCell true stagefive1 endfive1 false true true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covfive1100 : (List.range 90).all (coveredCell true stagefive1 endfive1 true false false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covfive1101 : (List.range 90).all (coveredCell true stagefive1 endfive1 true false true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem covfive1110 : (List.range 90).all (coveredCell true stagefive1 endfive1 true true false)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def covfive1111 : (List.range 90).all (coveredCell true stagefive1 endfive1 true true true)=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem coveredfive1 : coversStep true stagefive1 endfive1=true := by
  simp only [coversStep,sides,List.all_cons,List.all_nil,Sphere4SmallTable.radius,Bool.true_and,Bool.and_true,↓reduceIte,Bool.false_eq_true,covfive1000,covfive1001,covfive1010,covfive1011,covfive1100,covfive1101,covfive1110,covfive1111]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem acceptedfive0 : stageCertified true stagefive0=true := by
  simp only [stageCertified,stagefive0,List.all_append,Bool.true_and,g16_ok,g17_ok,g18_ok,g19_ok,g20_ok,g21_ok,g22_ok,g23_ok,g24_ok,g25_ok]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem acceptedfive1 : stageCertified true stagefive1=true := by
  simp only [stageCertified,stagefive1,List.all_append,Bool.true_and,g26_ok,g27_ok,g28_ok,g29_ok,g30_ok,g31_ok,g32_ok,g33_ok]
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
private theorem five_start : ∀ u v s (c : Fin (radius true)),
    binary (bits stagefive0.old u v s) c.val=1 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem five_end : ∀ u v s (c : Fin (radius true)),
    binary (bits endfive1 u v s) c.val=0 := by decide +kernel

variable {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem no_setup_five (b : Bridge true) (S : Setup true ι ν)
    (acceptedfive0 : stageCertified true stagefive0=true)
    (acceptedfive1 : stageCertified true stagefive1=true) : False := by
  have s0 := S.start_state _ five_start
  have s1 := S.next_state _ _ (step_sound true stagefive0 endfive0 b acceptedfive0 coveredfive0) s0
  have s2 := S.next_state _ _ (step_sound true stagefive1 endfive1 b acceptedfive1 coveredfive1) s1
  exact S.end_state_false _ s2 (fun i k => five_end (S.high i) (S.high k))

end Sphere4SmallFinish
end

-- Sphere4SmallConclusion
section
namespace Sphere4Conclusion

open Sphere4SmallFinish Sphere4SmallSetupFinal Sphere4SmallWitness Sphere4SmallVerifiedBridge

theorem no_five_of_close (close : TableClose true) : ¬ Possible 5 := by
  intro p
  obtain ⟨X,⟨S⟩⟩ := setup_of_possible true p
  exact no_setup_five (bridge true close) S acceptedfive0 acceptedfive1

end Sphere4Conclusion
end

theorem OMA.solution : OMA.R_arxiv_2609_31689_R2.H2 := by
  intro X hn hu ha hb hc hd
  have hr : (X.card : ℝ) = 22 := by exact_mod_cast hn
  apply Sphere4Conclusion.no_five_of_close (Sphere4Conclusion.proved_table_close true)
  exact ⟨X, hn, Finset.card_pos.mp (by omega), hu, ha, by simpa only [hr,Nat.cast_ofNat] using hb, hc, by simpa only [hr,Nat.cast_ofNat] using hd⟩
