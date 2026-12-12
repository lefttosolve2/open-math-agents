import OMAReductions.R_arxiv_2609_31689_R2

/- Certificate checks are intentionally synchronised in small groups through
   private proof-valued definitions, so independent pending proofs do not
   exhaust memory. Each numerical proof is still checked by kernel reduction. -/


/- Seven-dimensional branch. The weights are signed, biased by 2^36 and stored as
   consecutive 37-bit fields. Both the inequality test and the coverage proof use
   the actual decoded inputs. All numerical checks run by kernel reduction. -/

-- Sphere4D7LayerCore
section
namespace Sphere4D7Layers

abbrev Mask := Bool → Fin 192 → Bool

def liveNode (M : Mask) (s : Bool) (h : Fin 384) : Prop :=
  ∃ k : Fin 192, M s k = true ∧
    (h.val = k.val ∨ h.val = k.val+1 ∨ h.val = 384-k.val ∨ h.val = 383-k.val)

def allowed (M : Mask) (s : Bool) (x : ℝ) : Prop :=
  ∃ k : Fin 192, M s k = true ∧ ∃ z : ℤ, ∃ o : Bool,
    let y := if o then -(x - 384*(z : ℝ)) else x - 384*(z : ℝ)
    (k.val : ℝ) ≤ y ∧ y ≤ (k.val : ℝ)+1

def node (j : ℤ) : Fin 384 := ⟨(j % 384).toNat, by omega⟩

private theorem choose_cell (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 192) :
    ∃ k : Fin 192, (k.val : ℝ) ≤ y ∧ y ≤ (k.val : ℝ)+1 := by
  by_cases e : y = 192
  · refine ⟨⟨191, by decide⟩, ?_, ?_⟩ <;> norm_num [e]
  have hy'' : y < 192 := lt_of_le_of_ne hy' e
  have hk0 : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy
  have hk1 : ⌊y⌋ < 192 := Int.floor_lt.mpr (by simpa using hy'')
  have hc : (⌊y⌋.toNat : ℝ) = (⌊y⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hk0
  refine ⟨⟨⌊y⌋.toNat, by omega⟩, ?_, ?_⟩
  · exact hc.le.trans (Int.floor_le y)
  · rw [hc]; exact (Int.lt_floor_add_one y).le

theorem allowed_full (M : Mask) (hM : ∀ s k, M s k = true) (s : Bool) (x : ℝ) :
    allowed M s x := by
  let z : ℤ := ⌊x / 384⌋
  have hlo : (z : ℝ) ≤ x / 384 := Int.floor_le _
  have hhi : x / 384 < (z : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases e : x - 384*(z : ℝ) ≤ 192
  · obtain ⟨k,hk,hk'⟩ := choose_cell (x - 384*(z : ℝ)) (by linarith) e
    exact ⟨k,hM s k,z,false,hk,hk'⟩
  · obtain ⟨k,hk,hk'⟩ := choose_cell (-(x - 384*((z+1 : ℤ) : ℝ)))
      (by push_cast; linarith) (by push_cast; linarith)
    exact ⟨k,hM s k,z+1,true,hk,hk'⟩

theorem all_forbidden (M : Mask) (hM : ∀ s k, M s k = false) (s : Bool) (x : ℝ) :
    ¬ allowed M s x := by
  rintro ⟨k,hk,-⟩
  simp [hM] at hk

theorem advance {ι : Type*} (S : ι → ι → Bool) (x : ι → ℝ)
    (M M' : Mask)
    (old : ∀ i k, i ≠ k → allowed M (S i k) (x k - x i))
    (exclude : ∀ i k, i ≠ k → ∀ c : Fin 192, M (S i k) c = true →
      M' (S i k) c = false → ∀ (z : ℤ) (o : Bool),
      let y := if o then -(x k - x i - 384*(z : ℝ)) else x k - x i - 384*(z : ℝ)
      (c.val : ℝ) ≤ y → y ≤ (c.val : ℝ)+1 → False) :
    ∀ i k, i ≠ k → allowed M' (S i k) (x k - x i) := by
  intro i k h
  obtain ⟨c,hc,z,o,left,right⟩ := old i k h
  cases e : M' (S i k) c
  · exact (exclude i k h c hc e z o left right).elim
  · exact ⟨c,e,z,o,left,right⟩

end Sphere4D7Layers
end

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

-- Sphere4AlgebraicCell
section
open scoped BigOperators
namespace Sphere4AlgebraicCell

structure Box where
  lo : ℚ
  hi : ℚ
deriving DecidableEq

def Box.Valid (b : Box) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)

def pt (q : ℚ) : Box := ⟨q,q⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def sub (a b : Box) : Box := add a (neg b)
def mul (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
    max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

def inv (a : Box) : Box := ⟨a.hi⁻¹,a.lo⁻¹⟩
def div (a b : Box) : Box := mul a (inv b)

def rt (a : Box) : Box :=
  let N : ℕ := 100000000
  let L := Nat.sqrt (Int.toNat (⌊a.lo*(N : ℚ)^2⌋))
  let U := Nat.sqrt (Int.toNat (⌊a.hi*(N : ℚ)^2⌋))
  ⟨(L : ℚ)/N, ((U+1 : ℕ) : ℚ)/N⟩

def rootOK (a : Box) : Prop := 0 ≤ (rt a).lo ∧ 0 ≤ (rt a).hi ∧
  (rt a).lo^2 ≤ a.lo ∧ a.hi ≤ (rt a).hi^2

instance (a : Box) : Decidable (rootOK a) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem pt_valid (a : ℚ) : (pt a).Valid (a : ℝ) := by simp [Box.Valid,pt]

theorem add_valid {a b : Box} {x y : ℝ} (ha : a.Valid x) (hb : b.Valid y) :
    (add a b).Valid (x+y) := by
  unfold Box.Valid add
  push_cast
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem neg_valid {a : Box} {x : ℝ} (ha : a.Valid x) : (neg a).Valid (-x) := by
  unfold Box.Valid neg
  push_cast
  exact ⟨neg_le_neg ha.2,neg_le_neg ha.1⟩

theorem sub_valid {a b : Box} {x y : ℝ} (ha : a.Valid x) (hb : b.Valid y) :
    (sub a b).Valid (x-y) := by
  simpa only [sub_eq_add_neg,sub] using add_valid ha (neg_valid hb)

private theorem product_interval {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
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

theorem mul_valid {a b : Box} {x y : ℝ} (ha : a.Valid x) (hb : b.Valid y) :
    (mul a b).Valid (x*y) := by
  unfold Box.Valid mul
  push_cast
  exact product_interval ha hb

theorem inv_valid {a : Box} {x : ℝ} (ha : a.Valid x) (hh : 0 < a.lo) :
    (inv a).Valid (x⁻¹) := by
  have hp : (0 : ℝ) < a.lo := by exact_mod_cast hh
  unfold Box.Valid inv
  push_cast
  exact ⟨inv_anti₀ (hp.trans_le ha.1) ha.2,inv_anti₀ hp ha.1⟩

theorem div_valid {a b : Box} {x y : ℝ} (ha : a.Valid x) (hb : b.Valid y) (hh : 0 < b.lo) :
    (div a b).Valid (x/y) := by
  simpa only [div_eq_mul_inv, div] using mul_valid ha (inv_valid hb hh)

theorem rt_valid {a : Box} {x : ℝ} (ha : a.Valid x) (hh : rootOK a) :
    (rt a).Valid (Real.sqrt x) := by
  obtain ⟨hl,hu,h₁,h₂⟩ := hh
  have l0 : (0 : ℝ) ≤ (rt a).lo := by exact_mod_cast hl
  have u0 : (0 : ℝ) ≤ (rt a).hi := by exact_mod_cast hu
  have le₁ : ((rt a).lo : ℝ)^2 ≤ (a.lo : ℝ) := by exact_mod_cast h₁
  have le₂ : (a.hi : ℝ) ≤ ((rt a).hi : ℝ)^2 := by exact_mod_cast h₂
  have hx : 0 ≤ x := (sq_nonneg _).trans (le₁.trans ha.1)
  have hs : (Real.sqrt x)^2=x := Real.sq_sqrt hx
  exact ⟨(sq_le_sq₀ l0 (Real.sqrt_nonneg _)).mp (by rw [hs]; exact le₁.trans ha.1),
    (sq_le_sq₀ (Real.sqrt_nonneg _) u0).mp (by rw [hs]; exact ha.2.trans le₂)⟩

theorem box_pos {a : Box} {x : ℝ} (ha : a.Valid x) (hp : 0 < a.lo) : 0 < x :=
  (show (0 : ℝ) < a.lo by exact_mod_cast hp).trans_le ha.1

def sign (b : Bool) : ℚ := if b then -1 else 1
def negBit (b : Bool) : ℚ := if b then 1 else 0
def scale (s : ℚ) (a : Box) : Box := mul (pt s) a
def sq (a : Box) : Box := mul a a
def powBox (B : Box) : ℕ → Box
  | 0 => pt 1
  | n+1 => mul (powBox B n) B

def den (a : Box) : Box := add (pt 1) (sq a)
def cosBox (b : Bool) (a : Box) : Box := div (scale (sign b) (sub (pt 1) (sq a))) (den a)
def sinBox (a : Box) : Box := div (scale 2 a) (den a)
def dotBox (c s C S : Box) : Box := add (mul c C) (mul s S)
def rad (c : Box) : Box := sub (pt 10) (scale (36/7) c)
def gram3Box (b : Bool) (c : Box) : Box := scale (1/3) (sub (scale (sign b) (rt (rad c))) (pt 1))
def budget (X Y : Box) (i j : ℕ) : Box :=
  scale (1/2) (add (mul (powBox X i) (powBox Y j)) (mul (powBox X j) (powBox Y i)))
def rawMoment (T : Box) : ℕ → ℕ → Box
  | 0, 2 => pt (333/7)
  | 0, 4 => pt (999/7)
  | 1, 1 => scale (111/7) T
  | 1, 3 => scale (333/7) T
  | 2, 2 => scale (333/7) (add (pt 1) (scale (2/9) (sq T)))
  | _, _ => pt 0

def targetB (T : Box) (i j : ℕ) : Box :=
  scale (1/35) (sub (sub (rawMoment T i j) (scale ((3:ℚ)^j) (powBox T i)))
    (scale ((3:ℚ)^i) (powBox T j)))
def featureB (X Y T : Box) (i j : ℕ) : Box := sub (budget X Y i j) (targetB T i j)
def weights : (Bool → Fin 9 → ℚ)
  | true => ![(-27682103405)/10^11,9931031461/10^11,5727134436/10^11,(-1389111441)/10^11,
        (-43400743121)/10^11,22693701180/10^11,23649629575/10^11,(-754384598)/10^11,(-98704372783)/10^11]
  | false => ![25132638949/10^11,(-1320616586)/10^11,(-9216347447)/10^11,(-2717437624)/10^11,
        41414407027/10^11,(-23798692339)/10^11,(-22371278929)/10^11,0,84263556527/10^11]
def initial (b a e : Bool) : Box :=
  pt (weights e 8*((negBit b+negBit a)/2-13/35)+
    (if e then 1 else (-1 : ℚ))*(negBit b*negBit a-(if e then 1 else 2)/35))
def mass (X Y T : Box) (b a e : Bool) : Box :=
  add (add (add (initial b a e) (scale (weights e 0) (featureB X Y T 0 1)))
    (add (scale (weights e 1) (featureB X Y T 0 2)) (scale (weights e 2) (featureB X Y T 0 3))))
  (add (add (add (scale (weights e 3) (featureB X Y T 0 4))
        (scale (weights e 4) (featureB X Y T 1 1)))
      (add (scale (weights e 5) (featureB X Y T 1 2)) (scale (weights e 6) (featureB X Y T 1 3))))
    (scale (weights e 7) (featureB X Y T 2 2)))

def anchorBox : Box := ⟨59789/100000,59790/100000⟩
def thirdBox (k : ℕ) : Box := ⟨(k:ℚ)/256-1,((k+1:ℕ):ℚ)/256-1⟩
def cellTest (k : ℕ) (s a b : Bool) : Bool :=
  let U := thirdBox k
  let C := cosBox true anchorBox
  let S := sinBox anchorBox
  let c := cosBox s U
  let v := dotBox c (sinBox U) C S
  let X := gram3Box a c
  let Y := gram3Box b v
  let T := gram3Box true C
  decide (0 < (den U).lo ∧ 0 < (den anchorBox).lo ∧
    rootOK (rad C) ∧ rootOK (rad c) ∧ rootOK (rad v) ∧
    0 < (mass X Y T a b true).lo ∧ 0 < (mass X Y T a b false).lo)

def bools : List Bool := [false,true]
def checkK (k : ℕ) : Bool := bools.all fun s => bools.all fun a => bools.all fun b => cellTest k s a b

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checked_first_four_boxes : (List.range 4).all checkK = true := by
  decide +kernel

def CellChecks : Prop :=
  ∀ k : ℕ, k < 512 → ∀ s a b : Bool, cellTest k s a b = true

theorem cell_checks_of_list (cert : (List.range 512).all checkK = true) : CellChecks := by
  intro k hk s a b
  have hh := List.all_eq_true.mp cert k (List.mem_range.mpr hk)
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hh s (by cases s <;> decide))
    a (by cases a <;> decide)) b (by cases b <;> decide)

theorem scale_valid (q : ℚ) {B : Box} {x : ℝ} (hx : B.Valid x) :
    (scale q B).Valid ((q : ℝ)*x) := mul_valid (pt_valid q) hx

theorem power_valid {B : Box} {x : ℝ} (hx : B.Valid x) (n : ℕ) :
    (powBox B n).Valid (x^n) := by
  induction n with
  | zero => simpa [powBox] using pt_valid 1
  | succ n ih => simpa only [powBox,pow_succ] using mul_valid ih hx

theorem square_valid {B : Box} {x : ℝ} (hx : B.Valid x) :
    (sq B).Valid (x^2) := by simpa only [pow_two,sq] using mul_valid hx hx

noncomputable def realCos (b : Bool) (t : ℝ) : ℝ :=
  (sign b : ℝ)*(1-t^2)/(1+t^2)

noncomputable def realSin (t : ℝ) : ℝ := 2*t/(1+t^2)

noncomputable def realGram3 (b : Bool) (c : ℝ) : ℝ :=
  ((sign b : ℝ)*Real.sqrt (10-(36/7 : ℝ)*c)-1)/3

theorem cos_valid {B : Box} {x : ℝ} (hx : B.Valid x) (h : 0 < (den B).lo) (b : Bool) :
    (cosBox b B).Valid (realCos b x) := by
  have one : (pt 1).Valid (1 : ℝ) := by simpa using pt_valid 1
  exact div_valid (scale_valid _ (sub_valid one (square_valid hx)))
    (add_valid one (square_valid hx)) h

theorem sin_valid {B : Box} {x : ℝ} (hx : B.Valid x) (h : 0 < (den B).lo) :
    (sinBox B).Valid (realSin x) := by
  have one : (pt 1).Valid (1 : ℝ) := by simpa using pt_valid 1
  have z := div_valid (scale_valid 2 hx) (add_valid one (square_valid hx)) h
  simpa [realSin,sinBox,den] using z

theorem gram_valid {B : Box} {x : ℝ} (hx : B.Valid x) (h : rootOK (rad B)) (b : Bool) :
    (gram3Box b B).Valid (realGram3 b x) := by
  have hh := sub_valid (pt_valid 10) (scale_valid (36/7) hx)
  have hr := rt_valid hh h
  have hy := scale_valid (1/3) (sub_valid (scale_valid (sign b) hr) (pt_valid 1))
  simpa only [realGram3,gram3Box,rad,Rat.cast_one,Rat.cast_ofNat,Rat.cast_div,
    Rat.cast_inv,Rat.cast_mul,div_eq_mul_inv,one_mul,mul_comm] using hy

theorem circle_param (c s : ℝ) (h : c^2+s^2=1) :
    ∃ b : Bool, ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧ c=realCos b t ∧ s=realSin t := by
  let b := decide (c < 0)
  let C := |c|
  let t := s/(1+C)
  have eqc : c=(sign b : ℝ)*C := by
    by_cases h : c < 0
    · simp [b,h,C,sign,abs_of_neg h]
    · simp [b,h,C,sign,abs_of_nonneg (le_of_not_gt h)]
  have hc : 0 ≤ C := abs_nonneg c
  have hp : 0 < 1+C := by linarith
  have hs : C^2+s^2=1 := by simpa [C,sq_abs] using h
  have sl : -1 ≤ s := by nlinarith only [h,sq_nonneg c]
  have su : s ≤ 1 := by nlinarith only [h,sq_nonneg c]
  have hh : 1+(s/(1+C))^2 ≠ 0 := by positivity
  refine ⟨b,t,?_,?_,?_,?_⟩
  · dsimp [t]; exact (le_div_iff₀ hp).2 (by linarith)
  · dsimp [t]; exact (div_le_iff₀ hp).2 (by linarith)
  · rw [eqc]; unfold realCos; dsimp [t]
    apply (eq_div_iff hh).2
    field_simp
    nlinarith only [hs,congrArg (fun a : ℝ => a*(sign b : ℝ)) hs]
  · unfold realSin; dsimp [t]
    apply (eq_div_iff hh).2
    field_simp
    nlinarith only [hs,congrArg (fun a : ℝ => a*s) hs]

noncomputable def realFeature (X Y T : ℝ) (i j : ℕ) : ℝ :=
  (X^i*Y^j+X^j*Y^i)/2 -
    (((3:ℝ)^(i+j))*Sphere4Angles.moment 37 7 (T/3) i j-(3:ℝ)^j*T^i-(3:ℝ)^i*T^j)/35

private theorem moment_valid {B : Box} {t : ℝ} (ht : B.Valid t) (i j : ℕ)
    (h : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨ (i=0 ∧ j=4) ∨
      (i=1 ∧ j=1) ∨ (i=1 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=2 ∧ j=2)) :
    (rawMoment B i j).Valid (((3:ℝ)^(i+j))*Sphere4Angles.moment 37 7 (t/3) i j) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa [rawMoment,Sphere4Angles.moment] using pt_valid 0
  · norm_num [rawMoment,Sphere4Angles.moment,Box.Valid,pt]
  · simpa [rawMoment,Sphere4Angles.moment] using pt_valid 0
  · norm_num [rawMoment,Sphere4Angles.moment,Box.Valid,pt]
  · have e : ((3:ℝ)^(1+1))*Sphere4Angles.moment 37 7 (t/3) 1 1 = ((111/7 : ℚ):ℝ)*t := by
      norm_num [Sphere4Angles.moment]; ring
    rw [e]; exact scale_valid _ ht
  · simpa [rawMoment,Sphere4Angles.moment] using pt_valid 0
  · have e : ((3:ℝ)^(1+3))*Sphere4Angles.moment 37 7 (t/3) 1 3 = ((333/7 : ℚ):ℝ)*t := by
      norm_num [Sphere4Angles.moment]; ring
    rw [e]; exact scale_valid _ ht
  · have e : ((3:ℝ)^(2+2))*Sphere4Angles.moment 37 7 (t/3) 2 2 =
        ((333/7 : ℚ):ℝ)*(↑(1:ℚ)+((2/9:ℚ):ℝ)*t^2) := by norm_num [Sphere4Angles.moment]; ring
    rw [e]
    exact scale_valid _ (add_valid (pt_valid 1) (scale_valid _ (square_valid ht)))

private theorem feature_valid {X Y T : Box} {x y t : ℝ} (hx : X.Valid x) (hy : Y.Valid y)
    (ht : T.Valid t) (i j : ℕ)
    (h : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨ (i=0 ∧ j=4) ∨
      (i=1 ∧ j=1) ∨ (i=1 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=2 ∧ j=2)) :
    (featureB X Y T i j).Valid (realFeature x y t i j) := by
  have hb := scale_valid (1/2) (add_valid (mul_valid (power_valid hx i) (power_valid hy j))
    (mul_valid (power_valid hx j) (power_valid hy i)))
  have hT := scale_valid (1/35) (sub_valid (sub_valid (moment_valid ht i j h)
    (scale_valid ((3:ℚ)^j) (power_valid ht i))) (scale_valid ((3:ℚ)^i) (power_valid ht j)))
  have e : realFeature x y t i j =
      ((1/2:ℚ):ℝ)*(x^i*y^j+x^j*y^i)-((1/35:ℚ):ℝ)*
      (((3:ℝ)^(i+j))*Sphere4Angles.moment 37 7 (t/3) i j-
        (((3:ℚ)^j:ℚ):ℝ)*t^i-(((3:ℚ)^i:ℚ):ℝ)*t^j) := by
    simp only [Rat.cast_pow,Rat.cast_ofNat]
    norm_num [realFeature]
    ring
  rw [e]
  exact sub_valid hb hT

noncomputable def realInitial (a b e : Bool) : ℝ :=
  (weights e 8 : ℝ)*(((negBit a : ℝ)+(negBit b : ℝ))/2-13/35)+
    (if e then 1 else (-1 : ℝ))*((negBit a : ℝ)*(negBit b : ℝ)-(if e then 1 else 2)/35)

noncomputable def realMass (X Y T : ℝ) (a b e : Bool) : ℝ :=
  ((realInitial a b e + (weights e 0 : ℝ)*realFeature X Y T 0 1)+
    ((weights e 1 : ℝ)*realFeature X Y T 0 2+(weights e 2 : ℝ)*realFeature X Y T 0 3))+
  ((((weights e 3 : ℝ)*realFeature X Y T 0 4+(weights e 4 : ℝ)*realFeature X Y T 1 1)+
    ((weights e 5 : ℝ)*realFeature X Y T 1 2+(weights e 6 : ℝ)*realFeature X Y T 1 3))+
    (weights e 7 : ℝ)*realFeature X Y T 2 2)

theorem mass_valid {X Y T : Box} {x y t : ℝ} (hx : X.Valid x) (hy : Y.Valid y)
    (ht : T.Valid t) (a b e : Bool) :
    (mass X Y T a b e).Valid (realMass x y t a b e) := by
  have z : (initial a b e).Valid (realInitial a b e) := by
    cases a <;> cases b <;> cases e <;> norm_num [initial,realInitial,Box.Valid,pt,weights,negBit]
  have e0 := scale_valid (weights e 0) (feature_valid hx hy ht 0 1 (by decide))
  have e1 := scale_valid (weights e 1) (feature_valid hx hy ht 0 2 (by decide))
  have e2 := scale_valid (weights e 2) (feature_valid hx hy ht 0 3 (by decide))
  have e3 := scale_valid (weights e 3) (feature_valid hx hy ht 0 4 (by decide))
  have e4 := scale_valid (weights e 4) (feature_valid hx hy ht 1 1 (by decide))
  have e5 := scale_valid (weights e 5) (feature_valid hx hy ht 1 2 (by decide))
  have e6 := scale_valid (weights e 6) (feature_valid hx hy ht 1 3 (by decide))
  have e7 := scale_valid (weights e 7) (feature_valid hx hy ht 2 2 (by decide))
  exact add_valid (add_valid (add_valid z e0) (add_valid e1 e2))
    (add_valid (add_valid (add_valid e3 e4) (add_valid e5 e6)) e7)

theorem third_cover (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 1) :
    ∃ k : ℕ, k < 512 ∧ (thirdBox k).Valid t := by
  let r : ℝ := 256*(t+1)
  have r0 : 0 ≤ r := by dsimp [r]; linarith
  have r1 : r ≤ 512 := by dsimp [r]; linarith
  by_cases h : r=512
  · refine ⟨511,by decide,?_⟩
    norm_num [thirdBox,Box.Valid]
    constructor <;> dsimp [r] at h <;> linarith
  let j := ⌊r⌋
  let k := Int.toNat j
  have hj : 0 ≤ j := Int.floor_nonneg.mpr r0
  have ek : (k : ℤ)=j := Int.toNat_of_nonneg hj
  have ek' : (k : ℝ)=(j : ℝ) := by exact_mod_cast ek
  have hL : (j : ℝ) ≤ r := Int.floor_le r
  have hU : r < (j : ℝ)+1 := Int.lt_floor_add_one r
  have hB : (k : ℝ) < 512 := by
    rw [ek']
    exact hL.trans_lt (lt_of_le_of_ne r1 h)
  refine ⟨k,by exact_mod_cast hB,?_⟩
  norm_num [thirdBox,Box.Valid]
  rw [ek']
  dsimp [r] at hL hU
  constructor <;> linarith

theorem actual_cell_point (cert : CellChecks) (r t : ℝ) (hr : anchorBox.Valid r)
    (h1 : -1 ≤ t) (h2 : t ≤ 1) (s a b : Bool) :
    let C := realCos true r
    let S := realSin r
    let c := realCos s t
    let T := realGram3 true C
    let X := realGram3 a c
    let Y := realGram3 b (c*C+realSin t*S)
    0 < realMass X Y T a b true ∧ 0 < realMass X Y T a b false := by
  obtain ⟨k,hk,ht⟩ := third_cover t h1 h2
  let U := thirdBox k
  let C := cosBox true anchorBox
  let S := sinBox anchorBox
  let c := cosBox s U
  let v := dotBox c (sinBox U) C S
  let X := gram3Box a c
  let Y := gram3Box b v
  let T := gram3Box true C
  have hf := cert k hk s a b
  change decide (0 < (den U).lo ∧ 0 < (den anchorBox).lo ∧
    rootOK (rad C) ∧ rootOK (rad c) ∧ rootOK (rad v) ∧
    0 < (mass X Y T a b true).lo ∧ 0 < (mass X Y T a b false).lo) = true at hf
  obtain ⟨hu,hd,hC,hc,hv,hP,hM⟩ := of_decide_eq_true hf
  have eC := cos_valid hr hd true
  have eS := sin_valid hr hd
  have ec := cos_valid ht hu s
  have es := sin_valid ht hu
  have ev := add_valid (mul_valid ec eC) (mul_valid es eS)
  have eX := gram_valid ec hc a
  have eY := gram_valid ev hv b
  have eT := gram_valid eC hC true
  exact ⟨box_pos (mass_valid eX eY eT a b true) hP,
    box_pos (mass_valid eX eY eT a b false) hM⟩

private def bitInt (a b : Bool) : ℤ := if a && b then 1 else 0

private theorem bit_cast (a b : Bool) :
    (bitInt a b : ℝ)=(negBit a : ℝ)*(negBit b : ℝ) := by
  cases a <;> cases b <;> norm_num [bitInt,negBit]

noncomputable def realBody (X Y T : ℝ) (a b e : Bool) : ℝ :=
  ((weights e 8 : ℝ)*(((negBit a : ℝ)+(negBit b : ℝ))/2-13/35)+
      (weights e 0 : ℝ)*realFeature X Y T 0 1)+
    ((weights e 1 : ℝ)*realFeature X Y T 0 2+(weights e 2 : ℝ)*realFeature X Y T 0 3)+
  ((((weights e 3 : ℝ)*realFeature X Y T 0 4+(weights e 4 : ℝ)*realFeature X Y T 1 1)+
    ((weights e 5 : ℝ)*realFeature X Y T 1 2+(weights e 6 : ℝ)*realFeature X Y T 1 3))+
    (weights e 7 : ℝ)*realFeature X Y T 2 2)

theorem cell_contradiction {ι : Type*} (cert : CellChecks) (s : Finset ι) (hs : s.card=35)
    (r : ℝ) (hr : anchorBox.Valid r) (X Y : ι → ℝ) (a b : ι → Bool)
    (rows : ∀ j ∈ s, ∃ side : Bool, ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧
      X j=realGram3 (a j) (realCos side t) ∧
      Y j=realGram3 (b j) (realCos side t*realCos true r+realSin t*realSin r))
    (countA : ∑ j ∈ s,(negBit (a j) : ℝ)=13)
    (countB : ∑ j ∈ s,(negBit (b j) : ℝ)=13)
    (m0 : ∑ j ∈ s, realFeature (X j) (Y j) (realGram3 true (realCos true r)) 0 1 = 0)
    (m1 : ∑ j ∈ s, realFeature (X j) (Y j) (realGram3 true (realCos true r)) 0 2 = 0)
    (m2 : ∑ j ∈ s, realFeature (X j) (Y j) (realGram3 true (realCos true r)) 0 3 = 0)
    (m3 : ∑ j ∈ s, realFeature (X j) (Y j) (realGram3 true (realCos true r)) 0 4 = 0)
    (m4 : ∑ j ∈ s, realFeature (X j) (Y j) (realGram3 true (realCos true r)) 1 1 = 0)
    (m5 : ∑ j ∈ s, realFeature (X j) (Y j) (realGram3 true (realCos true r)) 1 2 = 0)
    (m6 : ∑ j ∈ s, realFeature (X j) (Y j) (realGram3 true (realCos true r)) 1 3 = 0)
    (m7 : ∑ j ∈ s, realFeature (X j) (Y j) (realGram3 true (realCos true r)) 2 2 = 0) :
    False := by
  let T := realGram3 true (realCos true r)
  let f (e : Bool) (j : ι) := realBody (X j) (Y j) T (a j) (b j) e
  have ez : (∑ j ∈ s, (((negBit (a j) : ℝ)+(negBit (b j) : ℝ))/2-13/35)) = 0 := by
    simp only [div_eq_mul_inv,Finset.sum_sub_distrib, ← Finset.sum_mul,Finset.sum_add_distrib,
      countA,countB,Finset.sum_const,nsmul_eq_mul,hs]
    norm_num
  have ef (e : Bool) : (∑ j ∈ s,f e j)=0 := by
    simp only [f,realBody, Finset.sum_add_distrib, ← Finset.mul_sum, ez,
      m0,m1,m2,m3,m4,m5,m6,m7,T,mul_zero,add_zero]
  have pass (j : ι) (hj : j∈s) :
      0< realMass (X j) (Y j) T (a j) (b j) true ∧
      0< realMass (X j) (Y j) T (a j) (b j) false := by
    obtain ⟨side,t,hl,hu,hx,hy⟩ := rows j hj
    rw [hx,hy]
    exact actual_cell_point cert r t hr hl hu side (a j) (b j)
  have hNonempty : s.Nonempty := Finset.card_pos.mp (by omega)
  apply Sphere4Angles.squeeze_integer_sum s hNonempty (f true) (f false)
    (fun j => bitInt (a j) (b j)) 1 (ef true) (ef false)
  · intro j hj
    have hp := (pass j hj).1
    simp only [realMass,realInitial,if_true,one_mul] at hp
    simp only [hs,Int.cast_one,bit_cast,f,realBody]
    linarith only [hp]
  · intro j hj
    have hm := (pass j hj).2
    simp only [realMass,realInitial,Bool.false_eq_true,if_false,neg_one_mul] at hm
    simp only [hs,Int.cast_one,bit_cast,f,realBody]
    linarith only [hm]

end Sphere4AlgebraicCell
end

-- Sphere4SevenRow
section
open scoped BigOperators
namespace Sphere4Projection

private theorem row7_0 (t y : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1)
    (he : y^2 = 7+3 - (4 * ((7 : ℝ)+2) / 7)*t) :
    (-102 : ℝ) + (-25 : ℝ)*t + (72 : ℝ)*t^2 + (344 : ℝ)*y + (87 : ℝ)*(t*y)
      ≤ (1000 : ℝ)*(if y < 0 then -1 else 1) := by
  have ht : t = (10-y^2) * 7 / 36 := by linarith only [he]
  have habs : (11/5 : ℝ) ≤ |y| ∧ |y| ≤ (39/10 : ℝ) := by
    constructor
    · have H : (11/5 : ℝ)^2 ≤ y^2 := by linarith only [he,hr]
      simpa only [abs_of_nonneg (show (0:ℝ) ≤ 11/5 by norm_num)] using sq_le_sq.mp H
    · have H : y^2 ≤ (39/10 : ℝ)^2 := by linarith only [he,hl]
      simpa only [abs_of_nonneg (show (0:ℝ) ≤ 39/10 by norm_num)] using sq_le_sq.mp H
  rw [ht]
  apply sub_nonneg.mp
  by_cases hy : y < 0
  · rw [if_pos hy]
    have hy_bounds : (11/5 : ℝ) ≤ (-y) ∧ (-y) ≤ (39/10 : ℝ) := by
      simpa only [abs_of_neg hy] using habs
    have hg₁ : 0 ≤ (-y) - (11/5 : ℝ) := by linarith only [hy_bounds.1]
    have hg₂ : 0 ≤ (39/10 : ℝ) - (-y) := by linarith only [hy_bounds.2]
    calc
      0 ≤ (103216/250563 : ℝ) * ((-y) - (11/5 : ℝ))^0 * ((39/10 : ℝ) - (-y))^4 + (57811634/751689 : ℝ) * ((-y) - (11/5 : ℝ))^1 * ((39/10 : ℝ) - (-y))^3 + (44957234/250563 : ℝ) * ((-y) - (11/5 : ℝ))^2 * ((39/10 : ℝ) - (-y))^2 + (158949247/1503378 : ℝ) * ((-y) - (11/5 : ℝ))^3 * ((39/10 : ℝ) - (-y))^1 + (58643/751689 : ℝ) * ((-y) - (11/5 : ℝ))^4 * ((39/10 : ℝ) - (-y))^0 := by positivity
      _ = _ := by ring
  · rw [if_neg hy]
    have hy_bounds : (11/5 : ℝ) ≤ y ∧ y ≤ (39/10 : ℝ) := by
      simpa only [abs_of_nonneg (le_of_not_gt hy)] using habs
    have hg₁ : 0 ≤ y - (11/5 : ℝ) := by linarith only [hy_bounds.1]
    have hg₂ : 0 ≤ (39/10 : ℝ) - y := by linarith only [hy_bounds.2]
    calc
      0 ≤ (3172936/250563 : ℝ) * (y - (11/5 : ℝ))^0 * ((39/10 : ℝ) - y)^4 + (12782054/751689 : ℝ) * (y - (11/5 : ℝ))^1 * ((39/10 : ℝ) - y)^3 + (869444/250563 : ℝ) * (y - (11/5 : ℝ))^2 * ((39/10 : ℝ) - y)^2 + (3666697/1503378 : ℝ) * (y - (11/5 : ℝ))^3 * ((39/10 : ℝ) - y)^1 + (441998/751689 : ℝ) * (y - (11/5 : ℝ))^4 * ((39/10 : ℝ) - y)^0 := by positivity
      _ = _ := by ring

private theorem row7_1 (t y : ℝ) (hl : -1 ≤ t) (hr : t ≤ 1)
    (he : y^2 = 7+3 - (4 * ((7 : ℝ)+2) / 7)*t) :
    (-12 : ℝ) + (19 : ℝ)*t + (-100 : ℝ)*t^2 + (-318 : ℝ)*y + (-94 : ℝ)*(t*y)
      ≤ (-1000 : ℝ)*(if y < 0 then -1 else 1) := by
  have ht : t = (10-y^2) * 7 / 36 := by linarith only [he]
  have habs : (11/5 : ℝ) ≤ |y| ∧ |y| ≤ (39/10 : ℝ) := by
    constructor
    · have H : (11/5 : ℝ)^2 ≤ y^2 := by linarith only [he,hr]
      simpa only [abs_of_nonneg (show (0:ℝ) ≤ 11/5 by norm_num)] using sq_le_sq.mp H
    · have H : y^2 ≤ (39/10 : ℝ)^2 := by linarith only [he,hl]
      simpa only [abs_of_nonneg (show (0:ℝ) ≤ 39/10 by norm_num)] using sq_le_sq.mp H
  rw [ht]
  apply sub_nonneg.mp
  by_cases hy : y < 0
  · rw [if_pos hy]
    have hy_bounds : (11/5 : ℝ) ≤ (-y) ∧ (-y) ≤ (39/10 : ℝ) := by
      simpa only [abs_of_neg hy] using habs
    by_cases hy0 : (-y) ≤ (61/20 : ℝ)
    · have hg₁ : 0 ≤ (-y) - (11/5 : ℝ) := by linarith only [hy_bounds.1]
      have hg₂ : 0 ≤ (61/20 : ℝ) - (-y) := by linarith only [hy0]
      calc
        0 ≤ (268581760/751689 : ℝ) * ((-y) - (11/5 : ℝ))^0 * ((61/20 : ℝ) - (-y))^4 + (1787925440/2255067 : ℝ) * ((-y) - (11/5 : ℝ))^1 * ((61/20 : ℝ) - (-y))^3 + (3072108100/6765201 : ℝ) * ((-y) - (11/5 : ℝ))^2 * ((61/20 : ℝ) - (-y))^2 + (14679470/751689 : ℝ) * ((-y) - (11/5 : ℝ))^3 * ((61/20 : ℝ) - (-y))^1 + (1586465/334084 : ℝ) * ((-y) - (11/5 : ℝ))^4 * ((61/20 : ℝ) - (-y))^0 := by positivity
        _ = _ := by ring
    have hg₁ : 0 ≤ (-y) - (61/20 : ℝ) := by linarith only [hy0]
    have hg₂ : 0 ≤ (39/10 : ℝ) - (-y) := by linarith only [hy_bounds.2]
    calc
      0 ≤ (1586465/334084 : ℝ) * ((-y) - (61/20 : ℝ))^0 * ((39/10 : ℝ) - (-y))^4 + (13876900/751689 : ℝ) * ((-y) - (61/20 : ℝ))^1 * ((39/10 : ℝ) - (-y))^3 + (3050438710/6765201 : ℝ) * ((-y) - (61/20 : ℝ))^2 * ((39/10 : ℝ) - (-y))^2 + (6367302640/6765201 : ℝ) * ((-y) - (61/20 : ℝ))^3 * ((39/10 : ℝ) - (-y))^1 + (3435208420/6765201 : ℝ) * ((-y) - (61/20 : ℝ))^4 * ((39/10 : ℝ) - (-y))^0 := by positivity
      _ = _ := by ring
  · rw [if_neg hy]
    have hy_bounds : (11/5 : ℝ) ≤ y ∧ y ≤ (39/10 : ℝ) := by
      simpa only [abs_of_nonneg (le_of_not_gt hy)] using habs
    by_cases hy0 : y ≤ (61/20 : ℝ)
    · have hg₁ : 0 ≤ y - (11/5 : ℝ) := by linarith only [hy_bounds.1]
      have hg₂ : 0 ≤ (61/20 : ℝ) - y := by linarith only [hy0]
      calc
        0 ≤ (999040/751689 : ℝ) * (y - (11/5 : ℝ))^0 * ((61/20 : ℝ) - y)^4 + (305596160/2255067 : ℝ) * (y - (11/5 : ℝ))^1 * ((61/20 : ℝ) - y)^3 + (1921486900/6765201 : ℝ) * (y - (11/5 : ℝ))^2 * ((61/20 : ℝ) - y)^2 + (46218910/250563 : ℝ) * (y - (11/5 : ℝ))^3 * ((61/20 : ℝ) - y)^1 + (12829585/334084 : ℝ) * (y - (11/5 : ℝ))^4 * ((61/20 : ℝ) - y)^0 := by positivity
        _ = _ := by ring
    have hg₁ : 0 ≤ y - (61/20 : ℝ) := by linarith only [hy0]
    have hg₂ : 0 ≤ (39/10 : ℝ) - y := by linarith only [hy_bounds.2]
    calc
      0 ≤ (12829585/334084 : ℝ) * (y - (61/20 : ℝ))^0 * ((39/10 : ℝ) - y)^4 + (30758600/250563 : ℝ) * (y - (61/20 : ℝ))^1 * ((39/10 : ℝ) - y)^3 + (669201790/6765201 : ℝ) * (y - (61/20 : ℝ))^2 * ((39/10 : ℝ) - y)^2 + (107803360/6765201 : ℝ) * (y - (61/20 : ℝ))^3 * ((39/10 : ℝ) - y)^1 + (34862980/6765201 : ℝ) * (y - (61/20 : ℝ))^4 * ((39/10 : ℝ) - y)^0 := by positivity
      _ = _ := by ring

theorem row_degree_fourteen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → ι → ℝ) (hN : Fintype.card ι = 37) (I : Identities 37 7 G) (i : ι) :
    ((Finset.univ : Finset ι).filter fun j => H 7 G i j < 0).card = 14 := by
  classical
  let s := (Finset.univ : Finset ι).erase i
  have hs : s.card = 36 := by
    simp [s, Finset.card_erase_of_mem, hN]
  let n := (s.filter fun j => H 7 G i j < 0).card
  let e (j : ι) : ℝ := if H 7 G i j < 0 then -1 else 1
  have nsum : (∑ j ∈ s, (if H 7 G i j < 0 then (1 : ℝ) else 0)) = (n : ℝ) := by
    rw [← Finset.sum_filter]
    simp [n]
  have esum : (∑ j ∈ s, e j) = 36 - 2*(n : ℝ) := by
    have he j : e j = 1 - 2*(if H 7 G i j < 0 then (1 : ℝ) else 0) := by
      dsimp [e]
      split <;> norm_num
    simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one, hs, nsum]
  have pp := Finset.sum_le_sum (s := s) fun j hj =>
    row7_0 _ _ (I.cBound i j).1 (I.cBound i j).2 (I.entrySq i j (Finset.ne_of_mem_erase hj).symm)
  have pn := Finset.sum_le_sum (s := s) fun j hj =>
    row7_1 _ _ (I.cBound i j).1 (I.cBound i j).2 (I.entrySq i j (Finset.ne_of_mem_erase hj).symm)
  obtain ⟨h1,h2,h3,h4⟩ := erased_row_moments G I i
  change (∑ j ∈ s, C 37 7 G i j) = _ at h1
  change (∑ j ∈ s, (C 37 7 G i j)^2) = _ at h2
  change (∑ j ∈ s, H 7 G i j) = _ at h3
  change (∑ j ∈ s, C 37 7 G i j*H 7 G i j) = _ at h4
  change _ ≤ ∑ j ∈ s, (1000 : ℝ)*e j at pp
  change _ ≤ ∑ j ∈ s, (-1000 : ℝ)*e j at pn
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    h1, h2, h3, h4, esum, hs, Nat.cast_ofNat] at pp pn
  have hlo : (13 : ℝ) < n := by linarith only [pn]
  have hhi : (n : ℝ) < 15 := by linarith only [pp]
  have hloN : 13 < n := by exact_mod_cast hlo
  have hhiN : n < 15 := by exact_mod_cast hhi
  have heq : ((Finset.univ : Finset ι).filter fun j => H 7 G i j < 0).card = n := by
    have hh : ((Finset.univ : Finset ι).filter fun j => H 7 G i j < 0) =
        (s.filter fun j => H 7 G i j < 0) := by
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

-- Sphere4D7Arc
section
open scoped BigOperators
namespace Sphere4D7Arc

open Sphere4Projection Sphere4Angles Sphere4AlgebraicCell

variable {ι ν : Type*} [Fintype ι] [Fintype ν]

private theorem moment_symm (n d t : ℝ) (p q : ℕ) (hp : p+q ≤ 4) :
    moment n d t p q = moment n d t q p := by
  have a : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 := by omega
  have b : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 := by omega
  rcases a with rfl|rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl|rfl <;> rfl

omit [Fintype ι] in
theorem centered_feature {s : Finset ι} (X Y : ι → ℝ) (T : ℝ) (p q : ℕ)
    (hs : s.card=35) (hp : p+q ≤ 4)
    (hm : ∑ j ∈ s, (X j)^p*(Y j)^q =
      moment 37 7 T p q - T^p-T^q)
    (hn : ∑ j ∈ s, (X j)^q*(Y j)^p =
      moment 37 7 T q p - T^q-T^p) :
    ∑ j ∈ s, realFeature (3*X j) (3*Y j) (3*T) p q = 0 := by
  have hscale (x y : ℝ) (i j : ℕ) :
      (3*x)^i*(3*y)^j = ((3:ℝ)^(i+j)) * (x^i*y^j) := by rw [mul_pow,mul_pow,pow_add]; ring
  have hscale' (x : ℝ) (i j : ℕ) :
      (3:ℝ)^j*(3*x)^i = (3:ℝ)^(i+j)*x^i := by rw [mul_pow,pow_add]; ring
  have F (j : ι) : realFeature (3*X j) (3*Y j) (3*T) p q =
      (3:ℝ)^(p+q) * (((X j)^p*(Y j)^q+(X j)^q*(Y j)^p)/2 -
        (moment 37 7 T p q - T^p - T^q)/35) := by
    unfold realFeature
    rw [hscale,hscale,hscale',hscale',Nat.add_comm q p]
    have eT : (3*T)/3=T := by ring
    rw [eT]
    ring
  simp only [F, ← Finset.mul_sum, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_add_distrib,hm,hn,Finset.sum_const,nsmul_eq_mul,hs,moment_symm 37 7 T q p (by omega : q+p≤4)]
  push_cast
  ring

theorem count_after_two [DecidableEq ι] (a : ι → Bool) (i k : ι) (hik : i≠k)
    (ha : a i=false) (hb : a k=true)
    (hdeg : ((Finset.univ : Finset ι).filter fun j => a j=true).card=14) :
    ∑ j ∈ ((Finset.univ.erase i).erase k), (negBit (a j) : ℝ) = 13 := by
  have he (j : ι) : (negBit (a j) : ℝ) = if a j=true then 1 else 0 := by
    cases a j <;> simp [negBit]
  have hsum : ∑ j, (negBit (a j) : ℝ)=14 := by
    simp only [he, ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,hdeg]
    norm_num
  have hi : i∈(Finset.univ : Finset ι) := Finset.mem_univ i
  have hk : k∈(Finset.univ : Finset ι).erase i := Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_univ k⟩
  have e1 := Finset.sum_erase_add _ (fun j => (negBit (a j) : ℝ)) hi
  have e2 := Finset.sum_erase_add _ (fun j => (negBit (a j) : ℝ)) hk
  have e0 : (negBit (a i) : ℝ)=0 := by simp [ha,negBit]
  have ek : (negBit (a k) : ℝ)=1 := by simp [hb,negBit]
  rw [hsum,e0,add_zero] at e1
  rw [ek] at e2
  linarith only [e1,e2]

theorem exclude_arc_indexed [DecidableEq ι] [DecidableEq ν] (cert : CellChecks)
    (X : ι → ν → ℝ) (θ : ι → ℝ)
    (hN : Fintype.card ι=37)
    (hNorm : ∀ j, ∑ a, (X j a)^2=1)
    (h1 : ∀ a, ∑ j, X j a=0)
    (h2 : ∀ a b, ∑ j, X j a*X j b=(37/7:ℝ)*delta a b)
    (h3 : ∀ a b c, ∑ j, X j a*X j b*X j c=0)
    (h4 : ∀ a b c e, ∑ j, X j a*X j b*X j c*X j e =
      (37/(7*(7+2)):ℝ)*(delta a b*delta c e+delta a c*delta b e+delta a e*delta b c))
    (P : PhaseData 37 7 X θ)
    (hDeg : let G i j := dot (X i) (X j)
      ∀ i, ((Finset.univ : Finset ι).filter fun j => H 7 G i j < 0).card=14)
    (i k : ι) (hik : i≠k) (hNeg : H 7 (fun i j => dot (X i) (X j)) i k < 0)
    (r : ℝ) (hr : anchorBox.Valid r)
    (hc : Real.cos (θ k-θ i)=realCos true r) (hsin : Real.sin (θ k-θ i)=realSin r) : False := by
  classical
  let G i j := dot (X i) (X j)
  let s := (Finset.univ.erase i).erase k
  let b (i j : ι) : Bool := decide (H 7 G i j < 0)
  have hNc : (Fintype.card ι : ℝ)=37 := by exact_mod_cast hN
  have M : PairedMoments 37 7 G := paired_of_coordinate_moments X hNorm h1 h2 h3 h4
  have I : Identities 37 7 G := project_of_paired_moments G hNc (by norm_num) (by norm_num) M
  have hC : s.card=35 := by
    have hk : k∈(Finset.univ : Finset ι).erase i := Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_univ k⟩
    rw [show s=(Finset.univ.erase i).erase k by rfl,Finset.card_erase_of_mem hk,
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,hN]
  have rNegative : b i k=true := decide_eq_true hNeg
  have rNegative' : b k i=true := decide_eq_true (by rw [I.hSymm]; exact hNeg)
  have diagBit (j : ι) : b j j=false := by
    dsimp [b]
    rw [I.hDiag]
    exact decide_eq_false_iff_not.mpr (by norm_num)
  have hbEq (j : ι) : ((Finset.univ : Finset ι).filter fun l => b j l=true).card=14 := by
    simpa only [b,decide_eq_true_eq] using hDeg j
  have ca : ∑ j ∈ s, (negBit (b i j) : ℝ)=13 := count_after_two (b i) i k hik (diagBit i) rNegative (hbEq i)
  have cb : ∑ j ∈ s, (negBit (b k j) : ℝ)=13 := by
    have e : s=(Finset.univ.erase k).erase i := by
      ext x
      simp only [s,Finset.mem_erase,Finset.mem_univ,and_true]
      exact and_comm
    rw [e]
    exact count_after_two (b k) k i hik.symm (diagBit k) rNegative' (hbEq k)
  have Gram (a b' : ι) (h : a≠b') :
      3*G a b'=realGram3 (b a b') (Real.cos (θ b'-θ a)) := by
    have ht := point_from_phase I P (by norm_num : (7 : ℝ)+2 ≠0) a b' h
    change G a b' = ((if H 7 G a b' < 0 then -1 else 1) *
      Real.sqrt ((7:ℝ)+3-(4*((7:ℝ)+2)/7)*Real.cos (θ a-θ b'))-1)/((7:ℝ)+2) at ht
    have e : θ b'-θ a=-(θ a-θ b') := by ring
    rw [e,Real.cos_neg,ht]
    unfold realGram3
    by_cases hh : H 7 G a b'<0 <;> simp [b,sign,hh] <;> ring_nf
  have hTc : 3*G i k=realGram3 true (realCos true r) := by rw [Gram i k hik,rNegative,hc]
  have rows : ∀ j∈s, ∃ side : Bool, ∃ t : ℝ, -1 ≤ t ∧ t ≤ 1 ∧
      3*G i j=realGram3 (b i j) (realCos side t) ∧
      3*G k j=realGram3 (b k j) (realCos side t*realCos true r+realSin t*realSin r) := by
    intro j hj
    have hjk : j≠k := Finset.ne_of_mem_erase hj
    have hji : j≠i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    obtain ⟨side,t,tl,tu,tc,ts⟩ := circle_param (Real.cos (θ j-θ i)) (Real.sin (θ j-θ i))
      (Real.cos_sq_add_sin_sq _)
    refine ⟨side,t,tl,tu,?_,?_⟩
    · rw [Gram i j hji.symm,tc]
    · rw [Gram k j hjk.symm]
      have e : θ j-θ k=(θ j-θ i)-(θ k-θ i) := by ring
      rw [e,Real.cos_sub,tc,ts,hc,hsin]
  have moments (p q : ℕ) (h : p+q ≤ 4) :
      ∑ j ∈ s, (G i j)^p*(G k j)^q=moment 37 7 (G i k) p q-(G i k)^p-(G i k)^q :=
    erased_two_anchor_moment G 37 7 M.diag M.symm i k hik p q
      (two_anchor_moment X hNc hNorm h1 h2 h3 h4 i k h)
  have centered (p q : ℕ) (h : p+q≤4) :
      ∑ j ∈ s, realFeature (3*G i j) (3*G k j) (realGram3 true (realCos true r)) p q=0 := by
    rw [← hTc]
    exact centered_feature (G i) (G k) (G i k) p q hC h (moments p q h) (moments q p (by omega))
  exact cell_contradiction cert s hC r hr _ _ _ _ rows ca cb
    (centered 0 1 (by decide)) (centered 0 2 (by decide)) (centered 0 3 (by decide))
    (centered 0 4 (by decide)) (centered 1 1 (by decide)) (centered 1 2 (by decide))
    (centered 1 3 (by decide)) (centered 2 2 (by decide))

theorem exclude_arc_finset [DecidableEq (Fin 7 → ℝ)] (cert : CellChecks)
    (X : Finset (Fin 7 → ℝ)) (θ : X → ℝ)
    (hN : X.card=7*(7+3)/2+2)
    (hNorm : ∀ x∈X, ∑ a, (x a)^2=1)
    (h1 : ∀ a, ∑ x∈X, x a=0)
    (h2 : ∀ a b, ∑ x∈X, x a*x b=(X.card:ℝ)/7*delta a b)
    (h3 : ∀ a b c, ∑ x∈X, x a*x b*x c=0)
    (h4 : ∀ a b c e, ∑ x∈X, x a*x b*x c*x e =
      (X.card:ℝ)/(7*(7+2))*(delta a b*delta c e+delta a c*delta b e+delta a e*delta b c))
    (P : PhaseData 37 7 (fun i : X => i.val) θ)
    (i k : X) (hik : i≠k) (hNeg : H 7 (fun i j : X => dot i.val j.val) i k < 0)
    (r : ℝ) (hr : anchorBox.Valid r)
    (hc : Real.cos (θ k-θ i)=realCos true r)
    (hsin : Real.sin (θ k-θ i)=realSin r) : False := by
  have hn : X.card=37 := hN
  let G (i j : X) := dot i.val j.val
  have hh : Fintype.card X = 37 := (Fintype.card_coe X).trans hn
  have I : Identities 37 7 G := by
    have e : (X.card : ℝ)=37 := by exact_mod_cast hn
    simpa only [G,e,Nat.cast_ofNat] using project_of_finset X (by decide) hN hNorm h1 h2 h3 h4
  have hDeg (i : X) := row_degree_fourteen G hh I i
  refine exclude_arc_indexed cert (fun i : X => i.val) θ ((Fintype.card_coe X).trans hn)
    (fun i => hNorm i.val i.property) ?_ ?_ ?_ ?_ P hDeg i k hik hNeg r hr hc hsin
  · exact fun a => (Finset.sum_coe_sort X (fun x => x a)).trans (h1 a)
  · intro a b
    exact (Finset.sum_coe_sort X (fun x => x a*x b)).trans (by norm_num [hn] at h2 ⊢; exact h2 a b)
  · exact fun a b c => (Finset.sum_coe_sort X (fun x => x a*x b*x c)).trans (h3 a b c)
  · intro a b c e
    exact (Finset.sum_coe_sort X (fun x => x a*x b*x c*x e)).trans (by norm_num [hn] at h4 ⊢; exact h4 a b c e)

theorem has_phase_excluding_arc [DecidableEq (Fin 7 → ℝ)] (cert : CellChecks)
    (X : Finset (Fin 7 → ℝ))
    (hN : X.card=7*(7+3)/2+2)
    (hNorm : ∀ x∈X, ∑ a, (x a)^2=1)
    (h1 : ∀ a, ∑ x∈X, x a=0)
    (h2 : ∀ a b, ∑ x∈X, x a*x b=(X.card:ℝ)/7*delta a b)
    (h3 : ∀ a b c, ∑ x∈X, x a*x b*x c=0)
    (h4 : ∀ a b c e, ∑ x∈X, x a*x b*x c*x e =
      (X.card:ℝ)/(7*(7+2))*(delta a b*delta c e+delta a c*delta b e+delta a e*delta b c)) :
    ∃ θ : X → ℝ, PhaseData 37 7 (fun i : X => i.val) θ ∧
      ∀ i k : X, i≠k → H 7 (fun i j : X => dot i.val j.val) i k < 0 →
        ∀ r : ℝ, anchorBox.Valid r → Real.cos (θ k-θ i)=realCos true r →
          Real.sin (θ k-θ i)=realSin r → False := by
  have hn : X.card=37 := hN
  have e : (X.card : ℝ)=37 := by exact_mod_cast hn
  obtain ⟨θ,P⟩ := phase_of_finset X (by decide) hN hNorm h1 h2 h3 h4
  rw [e] at P
  exact ⟨θ,P,exclude_arc_finset cert X θ hN hNorm h1 h2 h3 h4 P⟩

end Sphere4D7Arc
end

-- Sphere4D7Dual
section
open scoped BigOperators
namespace Sphere4D7Dual

open Sphere4Angles Sphere4AlgebraicCell Sphere4Projection Sphere4D7Arc

abbrev D7Weight := Fin 9 → ℤ
def Pairs : Fin 8 → ℕ×ℕ := ![(0,1),(0,2),(0,3),(0,4),(1,1),(1,2),(1,3),(2,2)]

noncomputable def dual (w : D7Weight) (X Y T : ℝ) (a b σ : Bool) : ℝ :=
  (∑ j : Fin 8, (w j.castSucc : ℝ)*realFeature X Y T (Pairs j).1 (Pairs j).2) +
  (w 8 : ℝ)*(((negBit a : ℝ)+(negBit b : ℝ))/2-(14-(negBit σ : ℝ))/35)

noncomputable def testReal (w : D7Weight) (X Y T : ℝ) (a b σ : Bool) (ε K : ℤ) : ℝ :=
  dual w X Y T a b σ + (ε : ℝ)*((negBit a : ℝ)*(negBit b : ℝ)-(K : ℝ)/35)

variable {ι : Type*}

theorem dual_zero (s : Finset ι) (hs : s.card=35) (w : D7Weight)
    (X Y : ι → ℝ) (T : ℝ) (a b : ι → Bool) (σ : Bool)
    (sa : ∑ j∈s, (negBit (a j) : ℝ)=14-(negBit σ : ℝ))
    (sb : ∑ j∈s, (negBit (b j) : ℝ)=14-(negBit σ : ℝ))
    (M : ∀ k : Fin 8, ∑ j∈s, realFeature (X j) (Y j) T (Pairs k).1 (Pairs k).2=0) :
    ∑ j∈s, dual w (X j) (Y j) T (a j) (b j) σ = 0 := by
  unfold dual
  rw [Finset.sum_add_distrib,Finset.sum_comm,← Finset.mul_sum]
  simp only [←Finset.mul_sum,M,mul_zero,Finset.sum_const_zero,zero_add]
  have et : (∑ j∈s, (((negBit (a j) : ℝ)+(negBit (b j) : ℝ))/2-(14-(negBit σ : ℝ))/35)) = 0 := by
    simp only [div_eq_mul_inv,Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
      sa,sb, Finset.sum_const,nsmul_eq_mul,hs,Nat.cast_ofNat]
    ring
  rw [et,mul_zero]

private def common (a b : Bool) : ℤ := if a && b then 1 else 0

private lemma common_cast (a b : Bool) : (common a b : ℝ)=(negBit a : ℝ)*(negBit b : ℝ) := by
  cases a <;> cases b <;> norm_num [common,negBit]

theorem two_duals_exclude (s : Finset ι) (hs : s.card=35)
    (wp wm : D7Weight) (k P : ℤ) (hP : 0< P) (X Y : ι → ℝ) (T : ℝ) (a b : ι → Bool) (σ : Bool)
    (sa : ∑ j∈s, (negBit (a j) : ℝ)=14-(negBit σ : ℝ))
    (sb : ∑ j∈s, (negBit (b j) : ℝ)=14-(negBit σ : ℝ))
    (M : ∀ l : Fin 8, ∑ j∈s, realFeature (X j) (Y j) T (Pairs l).1 (Pairs l).2=0)
    (hp : ∀ j∈s, 0 < testReal wp (X j) (Y j) T (a j) (b j) σ P k)
    (hm : ∀ j∈s, 0 < testReal wm (X j) (Y j) T (a j) (b j) σ (-P) (k+1)) : False := by
  let f (j : ι) := dual wp (X j) (Y j) T (a j) (b j) σ / (P : ℝ)
  let g (j : ι) := dual wm (X j) (Y j) T (a j) (b j) σ / (P : ℝ)
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hpR : (0 : ℝ)<(P:ℝ) := by exact_mod_cast hP
  have ef : ∑ j∈s, f j=0 := by
    simp only [f,div_eq_mul_inv, ← Finset.sum_mul,dual_zero s hs wp X Y T a b σ sa sb M,zero_mul]
  have eg : ∑ j∈s, g j=0 := by
    simp only [g,div_eq_mul_inv, ← Finset.sum_mul,dual_zero s hs wm X Y T a b σ sa sb M,zero_mul]
  apply squeeze_integer_sum s hne f g (fun j => common (a j) (b j)) k
    ef eg
  · intro j hj
    have h := hp j hj
    simp only [testReal] at h
    have z := (lt_div_iff₀ hpR).2 (show
        ((k : ℝ)/35-(negBit (a j) : ℝ)*(negBit (b j) : ℝ))*(P:ℝ) <
        dual wp (X j) (Y j) T (a j) (b j) σ by linarith only [h])
    simp only [hs,common_cast,f]
    linarith only [z]
  · intro j hj
    have h := hm j hj
    simp only [testReal,Int.cast_neg,Int.cast_one,Int.cast_add] at h
    have z := (lt_div_iff₀ hpR).2 (show
        (-((k : ℝ)+1)/35+(negBit (a j) : ℝ)*(negBit (b j) : ℝ))*(P:ℝ) <
        dual wm (X j) (Y j) T (a j) (b j) σ by linarith only [h])
    simp only [hs,common_cast,g]
    linarith only [z]

theorem count_pruned {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → Bool)
    (i k : ι) (hk : i ≠ k) (ha : a i=false)
    (hdeg : ((Finset.univ : Finset ι).filter fun j => a j=true).card=14) :
    ∑ j ∈ ((Finset.univ.erase i).erase k), (negBit (a j) : ℝ) = 14-(negBit (a k) : ℝ) := by
  have he (j : ι) : (negBit (a j) : ℝ) = if a j=true then 1 else 0 := by
    cases a j <;> simp [negBit]
  have hsum : ∑ j, (negBit (a j) : ℝ)=14 := by
    simp only [he, ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,hdeg]
    norm_num
  have hi : i∈(Finset.univ : Finset ι) := Finset.mem_univ i
  have hj : k∈(Finset.univ : Finset ι).erase i := Finset.mem_erase.mpr ⟨hk.symm,Finset.mem_univ k⟩
  have e1 := Finset.sum_erase_add _ (fun j => (negBit (a j) : ℝ)) hi
  have e2 := Finset.sum_erase_add _ (fun j => (negBit (a j) : ℝ)) hj
  have h0 : (negBit (a i) : ℝ)=0 := by simp [ha,negBit]
  rw [hsum,h0,add_zero] at e1
  linarith only [e1,e2]

theorem certificate_excludes_two_anchors {ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [DecidableEq ν] (X : ι → ν → ℝ)
    (N : Fintype.card ι=37)
    (U : ∀ j, ∑ a, (X j a)^2=1)
    (h1 : ∀ a, ∑ j, X j a=0)
    (h2 : ∀ a b, ∑ j, X j a*X j b=(37/7 : ℝ)*delta a b)
    (h3 : ∀ a b c, ∑ j, X j a*X j b*X j c=0)
    (h4 : ∀ a b c e, ∑ j, X j a*X j b*X j c*X j e =
      (37/(7*(7+2)) : ℝ)*(delta a b*delta c e+delta a c*delta b e+delta a e*delta b c))
    (i k : ι) (hik : i≠k)
    (wp wm : D7Weight) (cut P : ℤ) (hP : 0< P) :
    let G i j := dot (X i) (X j)
    let b i j := decide (H 7 G i j < 0)
    let s := (Finset.univ.erase i).erase k
    let T := 3*G i k
    (∀ j∈s, 0< testReal wp (3*G i j) (3*G k j) T (b i j) (b k j) (b i k) P cut) →
    (∀ j∈s, 0< testReal wm (3*G i j) (3*G k j) T (b i j) (b k j) (b i k) (-P) (cut+1)) →
    False := by
  let G i j := dot (X i) (X j)
  let b (i j : ι) : Bool := decide (H 7 G i j < 0)
  let s := (Finset.univ.erase i).erase k
  let T := 3*G i k
  change (∀ j∈s, 0< testReal wp (3*G i j) (3*G k j) T (b i j) (b k j) (b i k) P cut) →
    (∀ j∈s, 0< testReal wm (3*G i j) (3*G k j) T (b i j) (b k j) (b i k) (-P) (cut+1)) → False
  intro hp hm
  have Nc : (Fintype.card ι : ℝ)=37 := by exact_mod_cast N
  have M := paired_of_coordinate_moments X U h1 h2 h3 h4
  have I : Identities 37 7 G := project_of_paired_moments G Nc (by norm_num) (by norm_num) M
  have bs (i j : ι) : b i j=b j i := by dsimp [b]; rw [I.hSymm i j]
  have hd (i : ι) : b i i=false := by
    dsimp [b]; rw [I.hDiag]; exact decide_eq_false_iff_not.mpr (by norm_num)
  have hdeg (i : ι) : ((Finset.univ : Finset ι).filter fun j => b i j=true).card=14 := by
    simpa only [b,decide_eq_true_eq] using row_degree_fourteen G N I i
  have eqs : s=(Finset.univ.erase k).erase i := by
    ext j
    simp only [s,Finset.mem_erase,Finset.mem_univ,and_true]
    exact and_comm
  have hS : s.card=35 := by
    have hj : k∈(Finset.univ : Finset ι).erase i := Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_univ k⟩
    rw [show s=(Finset.univ.erase i).erase k by rfl,Finset.card_erase_of_mem hj,
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,N]
  have ca := count_pruned (b i) i k hik (hd i) (hdeg i)
  have cb : ∑ j∈s, (negBit (b k j) : ℝ)=14-(negBit (b i k) : ℝ) := by
    rw [eqs, bs i k]
    exact count_pruned (b k) k i hik.symm (hd k) (hdeg k)
  have mm (p q : ℕ) (hh : p+q ≤4) :
      ∑ j ∈ s, (G i j)^p*(G k j)^q=moment 37 7 (G i k) p q-(G i k)^p-(G i k)^q :=
    erased_two_anchor_moment G 37 7 M.diag M.symm i k hik p q
      (two_anchor_moment X Nc U h1 h2 h3 h4 i k hh)
  have erased (l : Fin 8) :
      ∑ j∈s, realFeature (3*G i j) (3*G k j) T (Pairs l).1 (Pairs l).2=0 := by
    have hh : (Pairs l).1+(Pairs l).2≤4 := by fin_cases l <;> decide
    exact centered_feature (G i) (G k) (G i k) (Pairs l).1 (Pairs l).2 hS hh
      (mm _ _ hh) (mm _ _ (by omega))
  exact two_duals_exclude s hS wp wm cut P hP _ _ T (b i) (b k) (b i k) ca cb erased hp hm

end Sphere4D7Dual
end

-- Sphere4D7Layers
section
open scoped BigOperators

namespace Sphere4D7Layers

private theorem live_end (M : Mask) (s : Bool) (k : Fin 192)
    (hk : M s k = true) (a z : ℤ) (o : Bool)
    (ha : (k.val : ℤ) ≤ (if o then -(a-384*z) else a-384*z))
    (hb : (if o then -(a-384*z) else a-384*z) ≤ (k.val : ℤ)+1) :
    liveNode M s (node a) := by
  refine ⟨k,hk,?_⟩
  have hk' := k.isLt
  change ((a % 384).toNat = k.val ∨ (a % 384).toNat = k.val + 1 ∨
    (a % 384).toNat = 384-k.val ∨ (a % 384).toNat = 383-k.val)
  have hm := Int.emod_nonneg a (by decide : (384:ℤ) ≠ 0)
  have hu := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 384)
  cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha hb
  · have hh : a % 384 = a - 384*z := by omega
    omega
  · by_cases e : a-384*z = 0
    · have hh : a % 384 = 0 := by omega
      omega
    · have hh : a % 384 = a-384*z+384 := by omega
      omega

theorem supported_live (M : Mask) (s : Bool) (w : Fin 3 → ℝ) (a : Fin 3 → ℤ)
    (x : ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hx : ∑ i, w i*(a i : ℝ) = x) (ha : ∀ i j, a i-a j ≤ 1)
    (hm : allowed M s x) (i : Fin 3) (hi : 0 < w i) :
    liveNode M s (node (a i)) := by
  obtain ⟨k,hk,z,o,left,right⟩ := hm
  let av (j : Fin 3) : ℤ := if o then -(a j-384*z) else a j-384*z
  have hv : ∀ i j, av i-av j ≤ 1 := by
    intro i j
    have h₁ := ha i j
    have h₂ := ha j i
    cases o <;> simp [av] <;> omega
  have eh : ∑ j, w j*(av j : ℝ) =
    (if o then -(x-384*(z : ℝ)) else x-384*(z : ℝ)) := by
    cases o <;>
      simp [av,mul_sub,hx,Finset.sum_sub_distrib,← Finset.sum_mul,h1,mul_neg,Finset.sum_neg_distrib]
  have left' : ((k.val : ℤ) : ℝ) ≤ (if o then -(x-384*(z : ℝ)) else x-384*(z : ℝ)) := by
    push_cast; exact left
  have right' : (if o then -(x-384*(z : ℝ)) else x-384*(z : ℝ)) ≤
      (((k.val : ℤ)+1 : ℤ) : ℝ) := by
    push_cast; exact right
  obtain ⟨l,r⟩ := Sphere4Grid.supported_inside_strip w av _ hw h1 eh hv left' right' i hi
  exact live_end M s k hk (a i) z o l r

theorem allowed_translate (M : Mask) (s : Bool) (x : ℝ) (r : ℤ)
    (h : allowed M s x) : allowed M s (x + 384*(r : ℝ)) := by
  obtain ⟨k,hk,z,o,l,u⟩ := h
  have e : x + 384*(r : ℝ)-384*((z+r : ℤ) : ℝ)=x-384*(z : ℝ) := by push_cast; ring
  exact ⟨k,hk,z+r,o,by simpa only [e] using l,by simpa only [e] using u⟩

theorem allowed_neg (M : Mask) (s : Bool) (x : ℝ)
    (h : allowed M s x) : allowed M s (-x) := by
  obtain ⟨k,hk,z,o,l,u⟩ := h
  have e : -x-384*((-z : ℤ) : ℝ) = -(x-384*(z : ℝ)) := by push_cast; ring
  refine ⟨k,hk,-z,!o,?_,?_⟩ <;> cases o <;>
    simp only [e,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,neg_neg] at l u ⊢ <;>
    assumption

theorem covered_tri {x y : ℝ} (t : Sphere4Grid.Triangle x y) (M : Mask)
    (a b : Bool) (c : Fin 192) (hu : allowed M b x) (hv : allowed M a y)
    (hl : (c.val : ℝ) ≤ y-x) (hr : y-x ≤ (c.val : ℝ)+1)
    (i : Fin 3) (hi : 0 < t.w i) :
    liveNode M a (node (t.v i)) ∧ liveNode M b (node (t.u i)) ∧
    (t.v i-t.u i = (c.val : ℤ) ∨ t.v i-t.u i = (c.val : ℤ)+1) := by
  refine ⟨supported_live M a t.w t.v y t.nonneg t.sum_w t.sum_v t.v_width hv i hi,
    supported_live M b t.w t.u x t.nonneg t.sum_w t.sum_u t.u_width hu i hi,?_⟩
  have hl' : ((c.val : ℤ) : ℝ) ≤ y-x := by exact_mod_cast hl
  have hr' : y-x ≤ (((c.val : ℤ)+1 : ℤ) : ℝ) := by push_cast; exact hr
  obtain ⟨l,r⟩ := Sphere4Grid.supported_inside_strip t.w (fun j => t.v j-t.u j) (y-x)
    t.nonneg t.sum_w t.sum_diff t.diff_width hl' hr' i hi
  omega

theorem node_add_slot (u v : ℤ) (j : ℕ) (hj : v-u = (j : ℤ)) :
    (node v).val = ((node u).val + j) % 384 := by
  change (v%384).toNat = ((u%384).toNat+j)%384
  have hu := Int.emod_nonneg u (by decide : (384:ℤ) ≠ 0)
  have hv := Int.emod_nonneg v (by decide : (384:ℤ) ≠ 0)
  omega

open Sphere4D7Dual Sphere4AlgebraicCell

noncomputable def gram (b : Bool) (x : ℝ) : ℝ :=
  realGram3 b (Real.cos (Real.pi/192*x))

theorem gram_neg (b : Bool) (x : ℝ) : gram b (-x) = gram b x := by
  unfold gram
  rw [mul_neg, Real.cos_neg]

theorem gram_translate (b : Bool) (x : ℝ) (z : ℤ) :
    gram b (x + 384*(z : ℝ)) = gram b x := by
  unfold gram
  have e : Real.pi/192*(x+384*(z : ℝ)) = Real.pi/192*x+(z : ℝ)*(2*Real.pi) := by ring
  rw [e, Real.cos_add_int_mul_two_pi]

theorem gram_node (b : Bool) (j : ℤ) : gram b (node j).val = gram b j := by
  have h₁ := Int.emod_nonneg j (by decide : (384 : ℤ) ≠ 0)
  have e : ((node j).val : ℤ) = j % 384 := Int.toNat_of_nonneg h₁
  have ev : j = ((node j).val : ℤ)+384*(j/384) := by omega
  have er : (j : ℝ) = ((node j).val : ℝ)+384*((j/384 : ℤ) : ℝ) := by exact_mod_cast ev
  rw [er,gram_translate]

def CellSound (M : Mask) (σ : Bool) (c : Fin 192) (wp wm : D7Weight) (cut : ℤ) : Prop :=
  ∀ (a b : Bool) (x y : ℝ), allowed M b x → allowed M a y →
    (c.val : ℝ) ≤ y-x → y-x ≤ (c.val : ℝ)+1 →
    0 < testReal wp (gram a y) (gram b x) (gram σ (y-x)) a b σ 1000000000 cut ∧
    0 < testReal wm (gram a y) (gram b x) (gram σ (y-x)) a b σ (-1000000000) (cut+1)

def GridPositive (M : Mask) (σ : Bool) (c : Fin 192)
    (w : D7Weight) (margin : ℝ) (ε K : ℤ) : Prop :=
  ∀ (a b : Bool) (h l : Fin 384) (j : ℕ),
    liveNode M a h → liveNode M b l →
    (j = c.val ∨ j = c.val+1) → h.val = (l.val+j)%384 →
    margin < testReal w (gram a h.val) (gram b l.val) (gram σ j) a b σ ε K

def InterpolationSound (σ : Bool) (w : D7Weight) (margin : ℝ) (ε K : ℤ) : Prop :=
  ∀ (a b : Bool) (x y : ℝ) (T : Sphere4Grid.Triangle x y),
    (∀ i, 0 < T.w i → margin <
      testReal w (gram a (T.v i)) (gram b (T.u i)) (gram σ (T.v i-T.u i : ℤ)) a b σ ε K) →
    0 < testReal w (gram a y) (gram b x) (gram σ (y-x)) a b σ ε K

theorem cellSound_from_grid (M : Mask) (σ : Bool) (c : Fin 192) (wp wm : D7Weight)
    (cut : ℤ) (mp mm : ℝ)
    (gp : GridPositive M σ c wp mp 1000000000 cut)
    (gm : GridPositive M σ c wm mm (-1000000000) (cut+1))
    (ip : InterpolationSound σ wp mp 1000000000 cut)
    (im : InterpolationSound σ wm mm (-1000000000) (cut+1)) :
    CellSound M σ c wp wm cut := by
  intro a b x y hx hy hl hr
  obtain ⟨T⟩ := Sphere4Grid.triangle_exists x y
  have atGrid (w : D7Weight) (m : ℝ) (ε K : ℤ) (g : GridPositive M σ c w m ε K)
      (i : Fin 3) (hi : 0 < T.w i) :
      m < testReal w (gram a (T.v i)) (gram b (T.u i)) (gram σ (T.v i-T.u i : ℤ)) a b σ ε K := by
    obtain ⟨h,l,e⟩ := covered_tri T M a b c hx hy hl hr i hi
    have hj : ∃ j : ℕ, (j=c.val ∨ j=c.val+1) ∧ T.v i-T.u i=(j:ℤ) := by
      rcases e with e|e
      · exact ⟨c.val,Or.inl rfl,e⟩
      · exact ⟨c.val+1,Or.inr rfl,by push_cast; exact e⟩
    obtain ⟨j,hj,hd⟩ := hj
    have hp := g a b _ _ j h l hj (node_add_slot _ _ j hd)
    rw [gram_node,gram_node] at hp
    simpa only [hd,Int.cast_natCast] using hp
  exact ⟨ip a b x y T (atGrid wp mp _ _ gp), im a b x y T (atGrid wm mm _ _ gm)⟩

open Sphere4Projection Sphere4Angles

theorem exclude_cell_indexed {ι ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [DecidableEq ν] (X : ι → ν → ℝ) (θ : ι → ℝ)
    (N : Fintype.card ι=37)
    (U : ∀ j, ∑ a, (X j a)^2=1)
    (h1 : ∀ a, ∑ j, X j a=0)
    (h2 : ∀ a b, ∑ j, X j a*X j b=(37/7 : ℝ)*delta a b)
    (h3 : ∀ a b c, ∑ j, X j a*X j b*X j c=0)
    (h4 : ∀ a b c e, ∑ j, X j a*X j b*X j c*X j e =
      (37/(7*(7+2)) : ℝ)*(delta a b*delta c e+delta a c*delta b e+delta a e*delta b c))
    (P : PhaseData 37 7 X θ)
    (M : Mask) (c : Fin 192) (wp wm : D7Weight) (cut : ℤ)
    (i k : ι) (hik : i≠k) (z : ℤ) (o : Bool)
    (cc : let G i j := dot (X i) (X j)
          CellSound M (decide (H 7 G i k < 0)) c wp wm cut)
    (old : let G i j := dot (X i) (X j)
           let x i := 192*θ i/Real.pi
           ∀ i k, i≠k → allowed M (decide (H 7 G i k < 0)) (x k-x i))
    (inCell : let x i := 192*θ i/Real.pi
              let y := if o then -(x k-x i-384*(z : ℝ)) else x k-x i-384*(z : ℝ)
              (c.val : ℝ) ≤ y ∧ y ≤ (c.val : ℝ)+1) : False := by
  let G i j := dot (X i) (X j)
  let b i j := decide (H 7 G i j < 0)
  let s := (Finset.univ.erase i).erase k
  let x i := 192*θ i/Real.pi
  let orient (v : ℝ) := if o then -v else v
  change CellSound M (b i k) c wp wm cut at cc
  have ng (a : Bool) (v : ℝ) : gram a (orient v) = gram a v := by
    cases o <;> simp [orient,gram_neg]
  have na (a : Bool) (v : ℝ) (h : allowed M a v) : allowed M a (orient v) := by
    cases o
    · exact h
    · exact allowed_neg M a v h
  have sub_shift (a : Bool) (v : ℝ) : gram a (v-384*(z : ℝ)) = gram a v := by
    simpa only [Int.cast_neg,mul_neg,sub_eq_add_neg] using gram_translate a v (-z)
  have sa (a : Bool) (v : ℝ) (h : allowed M a v) : allowed M a (v-384*(z : ℝ)) := by
    simpa only [Int.cast_neg,mul_neg,sub_eq_add_neg] using allowed_translate M a v (-z) h
  let d := orient (x k-x i-384*(z : ℝ))
  change (c.val : ℝ) ≤ d ∧ d ≤ (c.val : ℝ)+1 at inCell
  have I : Identities 37 7 G :=
    project_of_paired_moments G (by exact_mod_cast N) (by norm_num) (by norm_num)
      (paired_of_coordinate_moments X U h1 h2 h3 h4)
  have hg (i j : ι) (hij : i≠j) : gram (b i j) (x j-x i) = 3*G i j := by
    have he : Real.pi/192*(x j-x i) = θ j-θ i := by
      dsimp [x]
      field_simp [Real.pi_ne_zero]
      <;> ring
    have hs : θ j-θ i = -(θ i-θ j) := by ring
    unfold gram
    rw [he,hs,Real.cos_neg,show G i j = _ from point_from_phase I P (by norm_num) i j hij]
    unfold realGram3
    by_cases h : H 7 (fun i j => dot (X i) (X j)) i j < 0 <;>
      simp [b,G,sign,h] <;> ring_nf
  have one (j : ι) (hj : j∈s) :
      0 < testReal wp (3*G i j) (3*G k j) (3*G i k) (b i j) (b k j) (b i k) 1000000000 cut ∧
      0 < testReal wm (3*G i j) (3*G k j) (3*G i k) (b i j) (b k j) (b i k) (-1000000000) (cut+1) := by
    have hjk := (Finset.ne_of_mem_erase hj).symm
    have hji := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm
    let t := orient (x j-x k)
    let v := orient (x j-x i-384*(z : ℝ))
    have e : v-t=d := by cases o <;> simp [v,t,d,orient] <;> ring
    have r := cc (b i j) (b k j) t v (na _ _ (old k j hjk)) (na _ _ (sa _ _ (old i j hji)))
      (e ▸ inCell.1) (e ▸ inCell.2)
    dsimp only [t,v] at r
    rw [e] at r
    simpa only [d,ng,sub_shift,hg i j hji,hg k j hjk,hg i k hik] using r
  exact certificate_excludes_two_anchors X N U h1 h2 h3 h4 i k hik wp wm cut 1000000000
    (by decide) (fun j hj => (one j hj).1) (fun j hj => (one j hj).2)

def StepSound (M M' : Mask) : Prop :=
  ∀ b c, M b c = true → M' b c = false →
    ∃ wp wm cut, CellSound M b c wp wm cut

theorem exclude_mask_chain {ι ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ν] [DecidableEq ν] (X : ι → ν → ℝ) (θ : ι → ℝ)
    (N : Fintype.card ι=37)
    (U : ∀ j, ∑ a, (X j a)^2=1)
    (h1 : ∀ a, ∑ j, X j a=0)
    (h2 : ∀ a b, ∑ j, X j a*X j b=(37/7 : ℝ)*delta a b)
    (h3 : ∀ a b c, ∑ j, X j a*X j b*X j c=0)
    (h4 : ∀ a b c e, ∑ j, X j a*X j b*X j c*X j e =
      (37/(7*(7+2)) : ℝ)*(delta a b*delta c e+delta a c*delta b e+delta a e*delta b c))
    (P : PhaseData 37 7 X θ)
    (M : ℕ → Mask) (L : ℕ)
    (start : ∀ b c, M 0 b c = true) (finish : ∀ b c, M L b c = false)
    (step : ∀ r < L, StepSound (M r) (M (r+1))) : False := by
  let G i j := dot (X i) (X j)
  let b i j := decide (H 7 G i j < 0)
  let x i := 192*θ i/Real.pi
  have live (r : ℕ) (hr : r ≤ L) :
      ∀ i k, i≠k → allowed (M r) (b i k) (x k-x i) := by
    induction r with
    | zero => exact fun i k _ => allowed_full (M 0) start (b i k) (x k-x i)
    | succ r ih =>
      have prev := ih (by omega)
      apply advance b x (M r) (M (r+1)) prev
      intro i k hik c hc hc' z o _y hl hu
      obtain ⟨wp,wm,cut,sc⟩ := step r (by omega) (b i k) c hc hc'
      exact exclude_cell_indexed X θ N U h1 h2 h3 h4 P (M r) c wp wm cut i k hik z o sc prev ⟨hl,hu⟩
  have non : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,k,hik⟩ := exists_pair_ne ι
  exact all_forbidden (M L) finish (b i k) (x k-x i) (live L le_rfl i k hik)

end Sphere4D7Layers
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

-- Sphere4D7Table
section
namespace Sphere4D7Table

def packed (s : Bool) (i : Nat) : Nat :=
  match s, i with
  | false, 1 => 0x5d724d179205d7b9ba9fa05d8b1cc8b905da0cdb50205dbcaa991905ddeae8a7f05e06d38cb605e351294a305e69638c7005ea3bd581005ee415da3505f2a61f9d105f7695a80a05fc8a3e6a2060207ecebf0607e17981f060e15ea0960614a4373e3061b8b4d3c30622ca0c044062a5f4804d063249caa42063a8852cd9064319957fd064bfc3e5bf06552ef0352065eb045a0406687ed18300672991fa18067cfdb52b60687ab1146206929fad960069dd9fec4006a9587501206b5197c86806c11b7e12906cd5cdf61e06d9dc03a5506e6974bf3406f38d17b5a0700bbc5135070e21b1559071bbd3949407298cb99b707378e8f3220745c117807075422b0d680762b1baad407716c95edf078051a5358078f5f4d140079e93f447f07adee03f5e07bd6be7dc707cd0c0e84007dccce96bf07ecaced33507fcaa91bf4080cc4525d9081cf8ade48082d4626cfe083dab435af084e268d97e085eb693852086f59e71f708800f1e72d0890d4d3a8408a1a9a512208b28c3536708c37b2ad7608d47530fa108e578f6ebb08f6853045b09079894ef90918b1e12080929cfd55f1093af136802094c14cda47095d3968361096e5dd7e3b097f80f29c60990a19289e09a1be960a709b2d6dfaa409c3e9561bb09d4f4e430409e5f878cf809f6f306ef50a07e3858a40a18c8ef96b0a29a243fd30a3a6e858ee0a4b2cbafb60a5bdbeec6f0a6c7b2f4020a7d098e7580a8d86222b60a9df003d150aae465077d0abe8828c5c0aceb4b0ee00adecb10a530aeeca7316f0afeb206dc40b0e80fdf0b0b1e368da880b2dd1eea6b0b3d525cd2f0b4cb7175000b5bff6071b0b6b2a7db3b0b7a37b7b020b89265a15f0b97f5b3a030ba6a5160cd0bb533d61410bc3a14b5f90bd1ecd08200be015c2eed0bee1b82f1e0bfbfd73a7b0c09bafaf560c1753818100c24c672aa40c32133c82f0c3f394fc7d0c4c381fd9a0c590f22b650c65bdd0f220c7243a5b160c7ea01ea1b0c8ad2bbf450c96db005790ca2b870f130cae6a9558a0cb9f0f79150cc54b240560cd078a98010cdb791928f0ce64c067e90cf0f10751e0cfb67b3c140d05afa633f0d0fc87b55d0d19b1d212a0d236b4b9220d2cf48b33f0d364d368b90d3f74f55c50d486b719600d5130575120d59c354cb30d62241a63d0d6a525a9900d724dca0430d7a161f5740d81ab135970d890c60e4a0d9039c4e260d9732fe49b0d9df7ce1c00da487f76310daae33f2e70db1096c9150db6fa48a030dbcb59e6ef0dc23b3b0ed0dc78aed8c50dcca486edb0dd187da30e0dd634bc4a10ddaab0421f0ddeea8a9460de2f32a6ec0de6c4c06ee0dea5f2b4160dedc24b80f0df0ee03b4b0df3e2384f90df69ecfaf00df923b21a50dfb70c9c190dfd8602bd00dff634b0c60e0108929610e0275cb26b0e03aae870a0e04a7e00ba0e056ca97430e05f93e0b80e064d991740e0669b7c130e064d991740e05f93e0b80e056ca97430e04a7e00ba0e03aae870a0e0275cb26b0e0108929610dff634b0c60dfd8602bd00dfb70c9c190df923b21a50df69ecfaf00df3e2384f90df0ee03b4b0dedc24b80f0dea5f2b4160de6c4c06ee0de2f32a6ec0ddeea8a9460ddaab0421f0dd634bc4a10dd187da30e0dcca486edb0dc78aed8c50dc23b3b0ed0dbcb59e6ef0db6fa48a030db1096c9150daae33f2e70da487f76310d9df7ce1c00d9732fe49b0d9039c4e260d890c60e4a0d81ab135970d7a161f5740d724dca0430d6a525a9900d62241a63d0d59c354cb30d5130575120d486b719600d3f74f55c50d364d368b90d2cf48b33f0d236b4b9220d19b1d212a0d0fc87b55d0d05afa633f0cfb67b3c140cf0f10751e0ce64c067e90cdb791928f0cd078a98010cc54b240560cb9f0f79150cae6a9558a0ca2b870f130c96db005790c8ad2bbf450c7ea01ea1b0c7243a5b160c65bdd0f220c590f22b650c4c381fd9a0c3f394fc7d0c32133c82f0c24c672aa40c1753818100c09bafaf560bfbfd73a7b0bee1b82f1e0be015c2eed0bd1ecd08200bc3a14b5f90bb533d61410ba6a5160cd0b97f5b3a030b89265a15f0b7a37b7b020b6b2a7db3b0b5bff6071b0b4cb7175000b3d525cd2f0b2dd1eea6b0b1e368da880b0e80fdf0b0afeb206dc40aeeca7316f0adecb10a530aceb4b0ee00abe8828c5c0aae465077d0a9df003d150a8d86222b60a7d098e7580a6c7b2f4020a5bdbeec6f0a4b2cbafb60a3a6e858ee0a29a243fd30a18c8ef96b0a07e3858a409f6f306ef509e5f878cf809d4f4e430409c3e9561bb09b2d6dfaa409a1be960a70990a19289e097f80f29c6096e5dd7e3b095d3968361094c14cda47093af1368020929cfd55f10918b1e120809079894ef908f6853045b08e578f6ebb08d47530fa108c37b2ad7608b28c3536708a1a9a51220890d4d3a8408800f1e72d086f59e71f7085eb693852084e268d97e083dab435af082d4626cfe081cf8ade48080cc4525d907fcaa91bf407ecaced33507dccce96bf07cd0c0e84007bd6be7dc707adee03f5e079e93f447f078f5f4d140078051a535807716c95edf0762b1baad4075422b0d680745c11780707378e8f32207298cb99b7071bbd39494070e21b15590700bbc513506f38d17b5a06e6974bf3406d9dc03a5506cd5cdf61e06c11b7e12906b5197c86806a95875012069dd9fec4006929fad9600687ab11462067cfdb52b60672991fa1806687ed1830065eb045a0406552ef0352064bfc3e5bf064319957fd063a8852cd9063249caa42062a5f4804d0622ca0c044061b8b4d3c30614a4373e3060e15ea0960607e17981f060207ecebf05fc8a3e6a205f7695a80a05f2a61f9d105ee415da3505ea3bd581005e69638c7005e351294a305e06d38cb605ddeae8a7f05dbcaa991905da0cdb50205d8b1cc8b905d7b9ba9fa05d724d179205d6f32b7cf
  | false, 2 => 0x258134d11f02588adad720259521f589025a691ee0d025bcfdf5cf025d866847e025f8cc28fa0261e2f87580264891568902677f25db2026ac537134026e5b56f6a02724193d24027677fc1e2027afe9e3d0027fd5883920284fcc77e0028a74688f502903c76be2029654fbdb9029cbdffeaf02a37788d2002aa819a09202b1dc344a702b9875542002c182f73d402c9cf10dbe02d26b94c1902db587148902e4959036a02ee22d672f02f80023bec03022d526fc030caa372db031776a0b1803229257887032dfd1dd950339b6af2d10345bec03ab035214feb61035eb911225036baa96a770378e926eb403867451ee103944b9fea003a26e9136d03b0dc9e2ff03bf95371eb03ce97c427703dde3a539d03ed783204a03fd54b9ec6040d7884052041de2cf0f3042e92d176b043f87b955f0450c0ac7ab04623cc86db0473fb227d00485fac7c8904983abd51404aaba000a104bd7784eb704d0723908d04e3a901a7a04f71abc590050ac63f144051eaa5853e0532c5cf33b05471763906055b9dce28f057057c0c14058543e6457059a60e2ef505afad546c105c527d203a05daceecc0b05f0a12f99c06069d1f9ae061cc13c10706330bfeb2706497bdbd0806600f427e80676c49cc1f068d9a4fbf906a48ebbe9806bba03d2df06d2cd2b26506ea13d9464070172970ba0718e7b02e10730716ccf807480e11ac2075fbbe04b3077779172f3078f43f207007a71aa9de807befb754f507d6e488b1b07eed4164d70806c84e8a8081ebf6021e0836b7784e4084eaec2fca0866a36afc9087e939a30c08967d79bee08ae5f323ff08c636ebefe08de02cedd308f5c103183090d6fb0e2509250d00dd2093c971c38809540c2ce16096b6a5dafa0982afda93f0999dad0c5009b0e96eece09c7d9e555b09deaa6615e09f559253c80a0be458fcb0a224a39d930a388902cef0a4e9ef17ff0a648a465cf0a7a4944cf90a8fda336330aa53b5bedc0aba6b0bb850acf6793a6e0ae42f485fa0af8c0827200b0d199e7d60b2138fd5690b351d042dc0b48c41cb320b5c2cb53ba0b6f5540e4a0b823c37b770b94e016cc60ba73f606ca0bb9589c34a0bcb2a5734b0bdcb3241230bedf19b2740bfee45aa2a0c0f8a06a660c1fe1496630c2fe8d34570c3f9f5af410c4f039d8b50c5e145ea970c6cd0688d50c7b368c3100c8945a163d0c96fc86e3d0ca45a2276a0cb15d610170cbe0536a0f0cca509ebfc0cd63e9c2cc0ce1ce3930f0cecfe87a3d0cf7cea10010d023da676e0d0c4ac102d0d15f5217a10d1f3c00a000d281e9f35d0d309c460af0d38b4460c30d4065f852b0d47b0be31d0d4e940144a0d550f337a70d5b21cf22b0d60cb56f850d660b562c00d6ae1606e60d6f4d11f880d734e0f94c0d76e406a620d7a0ead2f70d7ccdc1d910d7f210bf6e0d81085b8cb0d8283895240d839276b6c0d84350de330d846b41bc30d84350de330d839276b6c0d8283895240d81085b8cb0d7f210bf6e0d7ccdc1d910d7a0ead2f70d76e406a620d734e0f94c0d6f4d11f880d6ae1606e60d660b562c00d60cb56f850d5b21cf22b0d550f337a70d4e940144a0d47b0be31d0d4065f852b0d38b4460c30d309c460af0d281e9f35d0d1f3c00a000d15f5217a10d0c4ac102d0d023da676e0cf7cea10010cecfe87a3d0ce1ce3930f0cd63e9c2cc0cca509ebfc0cbe0536a0f0cb15d610170ca45a2276a0c96fc86e3d0c8945a163d0c7b368c3100c6cd0688d50c5e145ea970c4f039d8b50c3f9f5af410c2fe8d34570c1fe1496630c0f8a06a660bfee45aa2a0bedf19b2740bdcb3241230bcb2a5734b0bb9589c34a0ba73f606ca0b94e016cc60b823c37b770b6f5540e4a0b5c2cb53ba0b48c41cb320b351d042dc0b2138fd5690b0d199e7d60af8c0827200ae42f485fa0acf6793a6e0aba6b0bb850aa53b5bedc0a8fda336330a7a4944cf90a648a465cf0a4e9ef17ff0a388902cef0a224a39d930a0be458fcb09f559253c809deaa6615e09c7d9e555b09b0e96eece0999dad0c500982afda93f096b6a5dafa09540c2ce16093c971c38809250d00dd2090d6fb0e2508f5c10318308de02cedd308c636ebefe08ae5f323ff08967d79bee087e939a30c0866a36afc9084eaec2fca0836b7784e4081ebf6021e0806c84e8a807eed4164d707d6e488b1b07befb754f507a71aa9de8078f43f2070077779172f3075fbbe04b307480e11ac20730716ccf80718e7b02e1070172970ba06ea13d946406d2cd2b26506bba03d2df06a48ebbe98068d9a4fbf90676c49cc1f06600f427e806497bdbd0806330bfeb27061cc13c10706069d1f9ae05f0a12f99c05daceecc0b05c527d203a05afad546c1059a60e2ef5058543e6457057057c0c14055b9dce28f054717639060532c5cf33b051eaa5853e050ac63f14404f71abc59004e3a901a7a04d0723908d04bd7784eb704aaba000a104983abd5140485fac7c890473fb227d004623cc86db0450c0ac7ab043f87b955f042e92d176b041de2cf0f3040d788405203fd54b9ec603ed783204a03dde3a539d03ce97c427703bf95371eb03b0dc9e2ff03a26e9136d03944b9fea003867451ee10378e926eb4036baa96a77035eb911225035214feb610345bec03ab0339b6af2d1032dfd1dd9503229257887031776a0b18030caa372db03022d526fc02f80023bec02ee22d672f02e4959036a02db587148902d26b94c1902c9cf10dbe02c182f73d402b9875542002b1dc344a702aa819a09202a37788d20029cbdffeaf029654fbdb902903c76be2028a74688f50284fcc77e0027fd588392027afe9e3d0027677fc1e202724193d24026e5b56f6a026ac53713402677f25db2026489156890261e2f8758025f8cc28fa025d866847e025bcfdf5cf025a691ee0d0259521f58902588adad720258134d11f0257eb736fc
  | false, 3 => 0xf0d70c0ea00f11f0910100f19715bce00f23f4c8ac00f317d270b00f420d6d2f00f55a9369500f6c54c20000f8614ef2500fa2ef3c0700fc2e9c1f900fe60b32490100c5ad29701035e078dc01062a4871d01092afe6d2010c60c03fa010fcc2c7ef01136de93e6011746a3b32011b570fd41011f9fe7f57012421ec60b0128dde2e93012dd4967ca013306d6b0f013875774ed013e214fd9501440b3b135014a341682301509cc1ee60157461ee27015e311027c01655e79429016ccf3dec1017484418c3017c7e66b230184be8e8cd018d459862901961461096019f2bc25f201a88c92c1c01b237a488f01bc2dc57ff01c66fbe60e01d0fe5251101dbda3e5f101e7043902501f27cf19c601fe450ffcc020a5d33e650216c5f497c02237fe055d02308b7bf95023de9427ea024b99a499902599d084b60267f3c87c402769e3498902859c903130294ef129f702a495e6acc02b4912a3e402c4e0ee03e02d585352bb02e67df519102f7cb151fd03096c6e43a031b61cafb6032daae6f920340476ef5c0353370081003667929d66037a0d69b56038df32f3f103a229d9d6f03b6b0b909103cb870c74003e0ac03b7203f61ebe656040bde4bfc60421e9abdf904383fcd57c044edf8f9710465c7c1c0d047cf722f5d04946c6264804ac261f5d904c422e96c304dc614072b04f4df94cb2050d9c476b2052695aa0ca053fc9ff59b0559377b1c10572dc4270e058cb66bff505a6c40033a05c102f97cc05db71448df05f60cc0a370610d33fcaa062bc2872d00646d84f5eb06621244afa067d6e077fb0698e92c95f06b4813d7a806d033b8d2f06ebfe12c180707ddb546b0723d000a54073fd24bc8d075be1e4adf0777fc10cd907941e0d89207b0451099b07cc6e4880407e896dcf870804bbef6c10820da9b690083ceff71810858f913b570874f2fe0a70890dabee7f08acad5ba2d08c867d690808e4072f84a08ff88644fb091ae8713e60936245198f0951390023a096c23779f30986e0b34a009a16daf60909bbc7699f209d5eae1c2909efd51a0930a098317b3b0a22f1e38580a3c1e8a44c0a55061d39e0a6da5b2ae60a85fa666b00a9e015a3540ab5b7b64bf0acd1aa9e280ae4276b9bb0afadb3a02d0b11335c03c0b272d2161b0b3cc5e32cb0b51fb043500b66c9f17de0b7b3022ad90b8f2b1a7ca0ba2b8672260bb5d5a2c080bc88073cbb0bdab68d72f0bec75b00420bfdbba94f00c0e86550580c1ed39d1990c2ea17a1930c3dedf38710c4cb72031c0c5afb268750c68b83ce6d0c75eca9eed0c8296c4c9a0c8eb4f575c0c9a45b50cb0ca5478e05b0cafb91c7620cb9990e4ef0cc2e6239690ccb9f2ea020cd3c3143f40cdb50cbf900ce247603140ce8a5ee5520cee6ba701e0cf397ce28a0cf829bb2ed0cfc20d90b30cff7ca65fb0d023cb58f50d0460acd150d05e84640c0d06d34fe820d0721abca80d06d34fe820d05e84640c0d0460acd150d023cb58f50cff7ca65fb0cfc20d90b30cf829bb2ed0cf397ce28a0cee6ba701e0ce8a5ee5520ce247603140cdb50cbf900cd3c3143f40ccb9f2ea020cc2e6239690cb9990e4ef0cafb91c7620ca5478e05b0c9a45b50cb0c8eb4f575c0c8296c4c9a0c75eca9eed0c68b83ce6d0c5afb268750c4cb72031c0c3dedf38710c2ea17a1930c1ed39d1990c0e86550580bfdbba94f00bec75b00420bdab68d72f0bc88073cbb0bb5d5a2c080ba2b8672260b8f2b1a7ca0b7b3022ad90b66c9f17de0b51fb043500b3cc5e32cb0b272d2161b0b11335c03c0afadb3a02d0ae4276b9bb0acd1aa9e280ab5b7b64bf0a9e015a3540a85fa666b00a6da5b2ae60a55061d39e0a3c1e8a44c0a22f1e38580a098317b3b09efd51a09309d5eae1c2909bbc7699f209a16daf6090986e0b34a0096c23779f30951390023a0936245198f091ae8713e608ff88644fb08e4072f84a08c867d690808acad5ba2d0890dabee7f0874f2fe0a70858f913b57083ceff71810820da9b6900804bbef6c107e896dcf8707cc6e4880407b0451099b07941e0d8920777fc10cd9075be1e4adf073fd24bc8d0723d000a540707ddb546b06ebfe12c1806d033b8d2f06b4813d7a80698e92c95f067d6e077fb06621244afa0646d84f5eb062bc2872d00610d33fcaa05f60cc0a3705db71448df05c102f97cc05a6c40033a058cb66bff50572dc4270e0559377b1c1053fc9ff59b052695aa0ca050d9c476b204f4df94cb204dc614072b04c422e96c304ac261f5d904946c62648047cf722f5d0465c7c1c0d044edf8f97104383fcd57c0421e9abdf9040bde4bfc603f61ebe65603e0ac03b7203cb870c74003b6b0b909103a229d9d6f038df32f3f1037a0d69b5603667929d66035337008100340476ef5c032daae6f92031b61cafb603096c6e43a02f7cb151fd02e67df519102d585352bb02c4e0ee03e02b4912a3e402a495e6acc0294ef129f702859c9031302769e349890267f3c87c402599d084b6024b99a4999023de9427ea02308b7bf9502237fe055d0216c5f497c020a5d33e6501fe450ffcc01f27cf19c601e7043902501dbda3e5f101d0fe5251101c66fbe60e01bc2dc57ff01b237a488f01a88c92c1c019f2bc25f201961461096018d45986290184be8e8cd017c7e66b23017484418c3016ccf3dec101655e79429015e311027c0157461ee2701509cc1ee6014a341682301440b3b135013e214fd95013875774ed013306d6b0f012dd4967ca0128dde2e93012421ec60b011f9fe7f57011b570fd41011746a3b3201136de93e6010fcc2c7ef010c60c03fa01092afe6d201062a4871d01035e078dc0100c5ad29700fe60b324900fc2e9c1f900fa2ef3c0700f8614ef2500f6c54c20000f55a9369500f420d6d2f00f317d270b00f23f4c8ac00f19715bce00f11f0910100f0d70c0ea00f0bf0ed2b
  | false, 4 => 0x60a93ab4c0060cfc29720061100c61e00616a330db0061de5c5a400626cb8cb100631583a3f0063d902e380064b7873d70065b16c1330066c7176b60067f8f9e7a0069478eb94006ab35b93d006c3cf09dc006de4e85fb006fabe7b0a0071929da05007399c35f30075c21c23200780c7509d007a79a4f7d007d0a8c745007fc01581c00829b3372c00859ce2bb40088c628be2008c1813963008f93b9dba00933a3a65300970cbc048009b0c6d3e7009f3a83fed00a3983d47500a826dcda100ace7acdf500b1dbfd86600b70524a1f00bc647d3fd00c1fb673b900c7cb46cce00cdd58411500d41b8a91600da9ec8c1100e160af7c900e862b180100efa642dc400f72cd866100fef7e7238010708e3b41010f6141b68011802732ab0120ede7d12012a250c8720133a94aa0f013d7c0741201479ea2ae401521277a68015cd8dab210167f31974001736279fa1017f283a0c5018b458e7bd0197bba271601a48b96bc901b1b68123001bf3d6bb0b01cd215409401db632aba501ea03d290101f9041feb8020864d81aa021826b0b3f02284a4ef3d0238d0471e10249b91be22025b053dc32026cb50a842027ec8cc986029140ba98402a41cf6bad02b75d8e54402cb02795a002df0b99ebe02f378bbe3203084994678031d7dc18a2033314c9e7303490e1c4dd035f690f6ea037624e1918038d40b852003a4bba063503bc948d5b503d4ca5985303ed5bc5bbc040647794b5041f8c01db4043927d360004531948144046d5ea07ae0487f60368504a2dd7e14c04be130436104d9947021d04f55f82f7c051171e4d48052dc9250c4054a62ba6d705673c038c30584524715105a1a2b428605bf2a62bd005dce6540b905fad37300f0618ee94b8906373478fe80655a1cad89067433211720692e4feecd06b1b3d48d706d09bffd3806ef99ccec8070ea9770c1072dc72924c074ceefea77076c1d04488078b4d38cae07aa7b8dd0007c9a3e8add07e8c2234910807d20cf4f0826cf6b5710845b5fb4f408648171e4508832d7d33b08a1b5c564f08c015eda0808de499509308fc4c57b8b091a19cfbdd0937ad961d509550343d4a09721672dd6098ee2bf32b09ab63c7d7509c7952fdc209e3729f66f09fef7c4b990a1a20553800a34e80e6ef0a4f4ab71800a6944201e40a82d0259fd0a9beaafeeb0ab48fb48ee0accbb373210ae4694ab120afb96120200b123dc12a80b285c9e2fd0b3def0201d0b52f1596250b676025c7e0b7b37fe3c80b8e75903680ba115a06cb0bb3150ba570bc470c77fa0bd525e33590be531885a70bf490fb90f0c03419d3b30c1140ea2470c1e8c7c2360c2b220ab580c36ff6b9300c4222933b30c4c89957970c5632a5e210c5f1c184730c67446125f0c6eaa160ab0c754bededd0c7b28c18710c803f8b9930c848f693480c881799f090c8ad7801da0c8ccea0ec90c8dfca48ea0c8e61564b60c8dfca48ea0c8ccea0ec90c8ad7801da0c881799f090c848f693480c803f8b9930c7b28c18710c754bededd0c6eaa160ab0c67446125f0c5f1c184730c5632a5e210c4c89957970c4222933b30c36ff6b9300c2b220ab580c1e8c7c2360c1140ea2470c03419d3b30bf490fb90f0be531885a70bd525e33590bc470c77fa0bb3150ba570ba115a06cb0b8e75903680b7b37fe3c80b676025c7e0b52f1596250b3def0201d0b285c9e2fd0b123dc12a80afb96120200ae4694ab120accbb373210ab48fb48ee0a9beaafeeb0a82d0259fd0a6944201e40a4f4ab71800a34e80e6ef0a1a205538009fef7c4b9909e3729f66f09c7952fdc209ab63c7d75098ee2bf32b09721672dd609550343d4a0937ad961d5091a19cfbdd08fc4c57b8b08de499509308c015eda0808a1b5c564f08832d7d33b08648171e450845b5fb4f40826cf6b5710807d20cf4f07e8c22349107c9a3e8add07aa7b8dd00078b4d38cae076c1d04488074ceefea77072dc72924c070ea9770c106ef99ccec806d09bffd3806b1b3d48d70692e4feecd067433211720655a1cad8906373478fe80618ee94b8905fad37300f05dce6540b905bf2a62bd005a1a2b42860584524715105673c038c3054a62ba6d7052dc9250c4051171e4d4804f55f82f7c04d9947021d04be130436104a2dd7e14c0487f603685046d5ea07ae04531948144043927d3600041f8c01db4040647794b503ed5bc5bbc03d4ca5985303bc948d5b503a4bba0635038d40b8520037624e1918035f690f6ea03490e1c4dd033314c9e73031d7dc18a20308499467802f378bbe3202df0b99ebe02cb02795a002b75d8e54402a41cf6bad029140ba984027ec8cc986026cb50a842025b053dc320249b91be220238d0471e102284a4ef3d021826b0b3f020864d81aa01f9041feb801ea03d290101db632aba501cd215409401bf3d6bb0b01b1b68123001a48b96bc90197bba2716018b458e7bd017f283a0c501736279fa10167f319740015cd8dab2101521277a6801479ea2ae4013d7c074120133a94aa0f012a250c8720120ede7d12011802732ab010f6141b68010708e3b4100fef7e723800f72cd866100efa642dc400e862b180100e160af7c900da9ec8c1100d41b8a91600cdd58411500c7cb46cce00c1fb673b900bc647d3fd00b70524a1f00b1dbfd86600ace7acdf500a826dcda100a3983d475009f3a83fed009b0c6d3e700970cbc04800933a3a653008f93b9dba008c18139630088c628be200859ce2bb400829b3372c007fc01581c007d0a8c745007a79a4f7d00780c7509d0075c21c232007399c35f30071929da05006fabe7b0a006de4e85fb006c3cf09dc006ab35b93d0069478eb940067f8f9e7a0066c7176b60065b16c1330064b7873d70063d902e3800631583a3f00626cb8cb10061de5c5a400616a330db0061100c61e0060cfc29720060a93ab4c00609c648b1
  | true, 1 => 0xf8aabb223c0f8b409b4a50f8c38ad3640f8d93bbfad0f8f518a3c40f9171c95290f93f4197610f96d809f4d0f9a1d1971b0f9dc2b62bb0fa1c83e4e00fa62d0047b0faaf03b2b50fb0111f14c0fb58ecd96a0fbb685a2ca0fc19ccab410fc82b17e8e0fcf122de6d0fd650ecaef0fdde628af70fe5d0ab4ec0fee0f337840ff6a0762a70fff831f0691008b5d0dfc101237264af101c05b22db102620004c310308495d61103b31f1f0d1046268e40b105160df6eb105cdf55abd1068a05d3131074a25ebd31080e3c00c9108d62e44ff109a1e2c9df10a713f860410b442a5bdf10c1a89200410cf4419f3f10dd139a46110eb156fdcc10f947f82b11107a9918121116389b57f1124f37698a1133d885e031142e62dbeb11521ad4f29116174e4a091170f2c8871118092ef2eb119053ca16911a033cdddf11b0317269e11c04b3308311d07f8e8f311e0cd077a911f1322405a1201ad6e42912123d742fc1222e0c7ca2123395ff1d812445bb452f12553085bcd12661315e121277020b8211287fc11a4b1298ffd796612aa0c10f0512bb1f759a412cc38c1cb312dd56b609c12ee78172ac12ff9bae4f21310c048e0b1321e4b88e5133307d34701344287334813554576b5213665dc054e13777036c6613887bc4dae13997f597a313aa79e79a013bb6a6634f13cc4fd041513dd2924a7d13edf56639813feb39ba61140f62cf71a1420020fead1430906f20314410d02d61145176e47c01461cd3122814720f0970714823b9198b149251f14fd14a25153c1a14b238e786f14c207de9b514d1bd6e53214e158cf51514f0d93d7da15003df7faa150f86411c5151eb15e5e6152dbe985ad153cad3ac0a154b7c944ad155a2bf6b781568bab6bec1577282c0a3158573b12cb15939ca399715a1a2639c915af845452615bd41dba0015cada622ba15d84d5354f15e59a1d2d915f2c03072815ffbf00845160c9603610161944b19cd1625ca865c0163226ff4c6163e599c9f0164a61e102316563f519bd1661f176034166d77d83c01678d204b001683ff8a2ac168efff9d3a1699d2e729416a477e7fc916aeee946bf16b93686dea16c34f5c00716cd38b2bd416d6f22c3cd16e07b6bdea16e9d41736316f2fbd607016fbf25240b1704b737fbc170d4a3575e1715aafb0e8171dd93b43b1725d4aaaee172d9d0001f173531f4042173c93418f51743c0a58d1174ab9def4617517eaec6b17580ed80dc175e6a1fd921764904d3bf176a81294ae17703c7f19a1775c21bb97177b11ce37017802b6798517850ebadb91789bb9cf4b178e31e4cca1792716b3f117967a0b197179a4ba1198179de60bec117a1492c2b917a474e45f617a76918fa317aa25b059b17acaa92c4f17aef7aa6c317b10ce367b17b2ea2bb7117b48f7340b17b5fcabd1517b731c91b517b82ec0b6517b8f38a1ee17b9801eb6317b9d479c1f17b9f0986bd17b9d479c1f17b9801eb6317b8f38a1ee17b82ec0b6517b731c91b517b5fcabd1517b48f7340b17b2ea2bb7117b10ce367b17aef7aa6c317acaa92c4f17aa25b059b17a76918fa317a474e45f617a1492c2b9179de60bec1179a4ba119817967a0b1971792716b3f1178e31e4cca1789bb9cf4b17850ebadb917802b67985177b11ce3701775c21bb9717703c7f19a176a81294ae1764904d3bf175e6a1fd9217580ed80dc17517eaec6b174ab9def461743c0a58d1173c93418f5173531f4042172d9d0001f1725d4aaaee171dd93b43b1715aafb0e8170d4a3575e1704b737fbc16fbf25240b16f2fbd607016e9d41736316e07b6bdea16d6f22c3cd16cd38b2bd416c34f5c00716b93686dea16aeee946bf16a477e7fc91699d2e7294168efff9d3a1683ff8a2ac1678d204b00166d77d83c01661f17603416563f519bd164a61e1023163e599c9f0163226ff4c61625ca865c0161944b19cd160c960361015ffbf0084515f2c03072815e59a1d2d915d84d5354f15cada622ba15bd41dba0015af845452615a1a2639c915939ca3997158573b12cb1577282c0a31568bab6bec155a2bf6b78154b7c944ad153cad3ac0a152dbe985ad151eb15e5e6150f86411c515003df7faa14f0d93d7da14e158cf51514d1bd6e53214c207de9b514b238e786f14a25153c1a149251f14fd14823b9198b14720f097071461cd31228145176e47c014410d02d611430906f2031420020fead140f62cf71a13feb39ba6113edf56639813dd2924a7d13cc4fd041513bb6a6634f13aa79e79a013997f597a313887bc4dae13777036c6613665dc054e13554576b5213442873348133307d34701321e4b88e51310c048e0b12ff9bae4f212ee78172ac12dd56b609c12cc38c1cb312bb1f759a412aa0c10f051298ffd79661287fc11a4b1277020b82112661315e1212553085bcd12445bb452f123395ff1d81222e0c7ca212123d742fc1201ad6e42911f1322405a11e0cd077a911d07f8e8f311c04b3308311b0317269e11a033cdddf119053ca169118092ef2eb1170f2c8871116174e4a0911521ad4f291142e62dbeb1133d885e031124f37698a1116389b57f1107a99181210f947f82b110eb156fdcc10dd139a46110cf4419f3f10c1a89200410b442a5bdf10a713f8604109a1e2c9df108d62e44ff1080e3c00c91074a25ebd31068a05d313105cdf55abd105160df6eb1046268e40b103b31f1f0d10308495d61102620004c3101c05b22db101237264af1008b5d0dfc0fff831f0690ff6a0762a70fee0f337840fe5d0ab4ec0fdde628af70fd650ecaef0fcf122de6d0fc82b17e8e0fc19ccab410fbb685a2ca0fb58ecd96a0fb0111f14c0faaf03b2b50fa62d0047b0fa1c83e4e00f9dc2b62bb0f9a1d1971b0f96d809f4d0f93f4197610f9171c95290f8f518a3c40f8d93bbfad0f8c38ad3640f8b409b4a50f8aabb223c0f8a7a0c27a
  | true, 2 => 0x109948fa253109a87141dc109c991b2f2109f7ed912d10a33801e6310a7c43444310ad22f965f10b353c54a210ba55f6e3b10c228d84e410cacb9f09710d43d6c39d10de7d4cef910e98a3a72b10f5631a940110206c002e110f73eaa70111da947feb112ca573802113c66f6fdb114cec4b0dc115e33d773f11703bf38cf118302e6bbf119686e8d9011aac622a0811bfbeae23611d56e9737511ebd3dbe711202ec6ce24121ab62decf12332ef64de124c54913c4126624be4ba12809d31d6b129bbb9568412b77d8822f12d3e09f25e12f0e265f0c130e805ec4a132cb803032134b86c38b5136aea09141138adf3484613ab639f49413cc749ba9213ee0f75150141031707781432d7cc8121455ffc1f2f1479a683e66149dc94013614c2651f14214e77744a6e150cfccfedd1532f2dbacf1559567e863158024cb33d15a75ad0c0d15cef59ac0615f6f23182e161f4d9a4a7164804d77d2167114e8d6b169a7acb98b16c4337ab9316ee3bef1111718911f88817433001436176e1587cc017993ea53d717c4a84a6d517f04f67142181c30e9f5d184849c1092187496d99ed18a1152087f18cdc1823c218fa98eaff6192798470721954bc829f61982028a4f719af674afe419dce7b216b1a0a80adaba1a382f2c9b91a65f01eb471a93c074d731ac19d211b01aef8316f0f1b1d6f4b46c1b4b5eb4aa71b794e4b6d21ba73b09c631bd521ebf671c02fff06ad1c30d217df71c5e956582e1c8c46df18a1cb9e38d1c41ce7687ae451d14d2b6c531d421f523401d6f4b61e971d9c53fe0491dc936422dd1df5ef4db991e227c43cb01e4eda4b76f1e7b068fe681ea6fe407991ed2be90e9a1efe44b96c21f298df6d531f54978ab991f7f5ebb9181fa9e0d4da71fd41b273971ffe0b089d12027add45f5205100eb674207a01b44ac20a2ad9b6fd20cb02132df20f2fc93ef5211a9a9c5172141d9b14642168b75e348218f313517d21b544cea1521daefca57122002fceb3c22250289462224965aed00226d56fb6552290d4328a222b3db1f51522d669947a522f87d6c8ea231a1489ff3233b2cd7412235bc446ea8237bd8d3ce6239b688118c23ba715a69f23d8f173f1723f6e6ea89024144fe3ce824312a8e3de244d75214aa24692ddd78b2484530c74d249ee3012cd24b8dc17e7324d23cb65a024eb034bc1d25032e50f79251abc488672531abbec0f2547fb49d58255da989e2c2572b5290af25871cdb872259adf5fb9c25adfb7e40825c0700a05d25d23be051c25e35de8da625f3d515d372603a063fda2612bedab5026212f8bff5262ef194992263c041c02d264866548cc2654177b62f265f16d8982266963bf3012672fd8d297267be3ab8722684158e588268b92b4c1a26925aa902926986d007dc269dc95bbea26a26f667e726a65ed7a9926a9977163526ac190109a26ade35f37e26aef66fc9526af5221da326aef66fc9526ade35f37e26ac190109a26a9977163526a65ed7a9926a26f667e7269dc95bbea26986d007dc26925aa9029268b92b4c1a2684158e588267be3ab8722672fd8d297266963bf301265f16d89822654177b62f264866548cc263c041c02d262ef19499226212f8bff52612bedab502603a063fda25f3d515d3725e35de8da625d23be051c25c0700a05d25adfb7e408259adf5fb9c25871cdb8722572b5290af255da989e2c2547fb49d582531abbec0f251abc4886725032e50f7924eb034bc1d24d23cb65a024b8dc17e73249ee3012cd2484530c74d24692ddd78b244d75214aa24312a8e3de24144fe3ce823f6e6ea89023d8f173f1723ba715a69f239b688118c237bd8d3ce6235bc446ea8233b2cd7412231a1489ff322f87d6c8ea22d669947a522b3db1f5152290d4328a2226d56fb655224965aed002225028946222002fceb3c21daefca57121b544cea15218f313517d2168b75e3482141d9b1464211a9a9c51720f2fc93ef520cb02132df20a2ad9b6fd207a01b44ac205100eb6742027add45f51ffe0b089d11fd41b273971fa9e0d4da71f7f5ebb9181f54978ab991f298df6d531efe44b96c21ed2be90e9a1ea6fe407991e7b068fe681e4eda4b76f1e227c43cb01df5ef4db991dc936422dd1d9c53fe0491d6f4b61e971d421f523401d14d2b6c531ce7687ae451cb9e38d1c41c8c46df18a1c5e956582e1c30d217df71c02fff06ad1bd521ebf671ba73b09c631b794e4b6d21b4b5eb4aa71b1d6f4b46c1aef8316f0f1ac19d211b01a93c074d731a65f01eb471a382f2c9b91a0a80adaba19dce7b216b19af674afe41982028a4f71954bc829f61927984707218fa98eaff618cdc1823c218a1152087f187496d99ed184849c1092181c30e9f5d17f04f6714217c4a84a6d517993ea53d7176e1587cc0174330014361718911f88816ee3bef11116c4337ab93169a7acb98b167114e8d6b164804d77d2161f4d9a4a715f6f23182e15cef59ac0615a75ad0c0d158024cb33d1559567e8631532f2dbacf150cfccfedd14e77744a6e14c2651f142149dc9401361479a683e661455ffc1f2f1432d7cc8121410317077813ee0f7515013cc749ba9213ab639f494138adf34846136aea09141134b86c38b5132cb803032130e805ec4a12f0e265f0c12d3e09f25e12b77d8822f129bbb9568412809d31d6b126624be4ba124c54913c412332ef64de121ab62decf1202ec6ce2411ebd3dbe7111d56e9737511bfbeae23611aac622a08119686e8d90118302e6bbf11703bf38cf115e33d773f114cec4b0dc113c66f6fdb112ca573802111da947feb110f73eaa70110206c002e10f5631a94010e98a3a72b10de7d4cef910d43d6c39d10cacb9f09710c228d84e410ba55f6e3b10b353c54a210ad22f965f10a7c43444310a33801e63109f7ed912d109c991b2f2109a87141dc109948fa2531098deeddd7
  | true, 3 => 0x11ba4e3dca711bc4be289b11bf9d3ac9511c4422f03211ca3a9e38911d1865de3b11da2539e3a11e416f464611ef5b45c3611fbf1dc6ea1209da5cc1112191460d9b12299f78700123b7b28a35124ea6ebc7a126322312dd1278ec5ce96129004c791b12a86abe01512c21d8111212dd1c4551812f96632c021316fa647b81335d7e87451355fdbf1c513776adb136139a1e20d2d13be166656f13e35272c7b1409d0fe1fd143190b0d30145a902373c1484cdde58914b0485940a14dcfdfaf90150aed1901b153a13f7332156a70c7648159c01a912c15cec4a908d1602b7c10951637d8d7794166e25bf0d016a59c3677216de39e818e1717fc69b5b1752e13c28c178ee5cb1d417cc076cc9b180a4361ae4184996d45611889fed91c418cb786df3e190e007a342195193ce67e19962f2421319dbcf1dd101a227046a281a6a0f125b31ab2a7dd3ee1afc36ebf851b46b86b85f1b9228712b91bde82fa6821c2bc3ecf0d1c79e716b011cc8e82dc9e1d18c2d0a4c1d697285f731dbaf2bcda31e0d3ecce0e1e6051f63451eb42761b4b1f08ba211f41f5e052f3901fb4036ffe1200aafb0d66206204a8cea20b9fcf8d622112932c01c216bc1b7d2f21c582fc843221fd145593227aa6c8f4622d5fda9b0c2331cff5ff9238e17a8cba23eacea9dfc2447eece52324a571d8f402503517ac4a2561875369c25c00cf1aaa261edbd3efd267ded68c6726dd3b0f676273cbe18420279c6fc58a927fc494bcbd285c43d27c528bc587496f291c8041366297cb43c34029dced5ec982a3d24983582a9d52ce62f2afd70de9312b5d779e0a32bbd5fdabe92c1d225c09e2c7cb7e35d22cdc192cf602d3b3ef096d2d9a21e24062df8bab2ed42e5702114f02eb4f0aa8cc2f127f2b0372f6fa63f0722fcc5e93a5d3028a0d76ae308465bb24130dfa5f2a6c313a5a3596531947b402af31ee01d3f8f3246e6b8b87329f22bd0d632f6aeb74f7334d838652433a39a122d133f8eb4d02f344d7033c9b34a121cf10c34f3f933c7f3545ef840493596fdefc6635e71db5bb63636482402b36847698ee036d1a283c21371dc5657583768d8d16e237b2d66e3d237fbb7f658a38437738d45388a0e1a17838cf76949193913aab96bd3956a4b139539985ebca4939d8d3351a53a17fc8d71e3a55d5529343a92582c19b3acd7fdcf433b0747440283b3fa95caf83b76a13f87f3bac2a22cea3be03f5b0c93c12dc5b9e63c43fcb73e23c739c208903ca1b66a8233cce478911b3cf94b917f23d22bebae943d4a9d5eb903d70e3f91133d958f293933db89bb204d3dda067a36c3df9cc8cdff3e17eb19b973e345f757b43e4f271a2de3e683fa77793e7fa6e2e5c3e955ab830e3ea959397ce3ebba09f9403ecc2f4a1de3edb03bfd143ee81caea193ef378ebe773efd177484e3f04f76d0403f0b1821b1f3f0f7906b423f1219b81963f12f9f9e593f1219b81963f0f7906b423f0b1821b1f3f04f76d0403efd177484e3ef378ebe773ee81caea193edb03bfd143ecc2f4a1de3ebba09f9403ea959397ce3e955ab830e3e7fa6e2e5c3e683fa77793e4f271a2de3e345f757b43e17eb19b973df9cc8cdff3dda067a36c3db89bb204d3d958f293933d70e3f91133d4a9d5eb903d22bebae943cf94b917f23cce478911b3ca1b66a8233c739c208903c43fcb73e23c12dc5b9e63be03f5b0c93bac2a22cea3b76a13f87f3b3fa95caf83b0747440283acd7fdcf433a92582c19b3a55d5529343a17fc8d71e39d8d3351a539985ebca493956a4b13953913aab96bd38cf7694919388a0e1a17838437738d4537fbb7f658a37b2d66e3d23768d8d16e2371dc56575836d1a283c2136847698ee03636482402b35e71db5bb63596fdefc663545ef8404934f3f933c7f34a121cf10c344d7033c9b33f8eb4d02f33a39a122d1334d838652432f6aeb74f7329f22bd0d63246e6b8b8731ee01d3f8f31947b402af313a5a3596530dfa5f2a6c308465bb2413028a0d76ae2fcc5e93a5d2f6fa63f0722f127f2b0372eb4f0aa8cc2e5702114f02df8bab2ed42d9a21e24062d3b3ef096d2cdc192cf602c7cb7e35d22c1d225c09e2bbd5fdabe92b5d779e0a32afd70de9312a9d52ce62f2a3d249835829dced5ec98297cb43c340291c804136628bc587496f285c43d27c527fc494bcbd279c6fc58a9273cbe1842026dd3b0f676267ded68c67261edbd3efd25c00cf1aaa2561875369c2503517ac4a24a571d8f402447eece52323eacea9dfc238e17a8cba2331cff5ff922d5fda9b0c227aa6c8f46221fd14559321c582fc843216bc1b7d2f2112932c01c20b9fcf8d62206204a8cea200aafb0d661fb4036ffe11f5e052f3901f08ba211f41eb42761b4b1e6051f63451e0d3ecce0e1dbaf2bcda31d697285f731d18c2d0a4c1cc8e82dc9e1c79e716b011c2bc3ecf0d1bde82fa6821b9228712b91b46b86b85f1afc36ebf851ab2a7dd3ee1a6a0f125b31a227046a2819dbcf1dd1019962f24213195193ce67e190e007a34218cb786df3e1889fed91c4184996d4561180a4361ae417cc076cc9b178ee5cb1d41752e13c28c1717fc69b5b16de39e818e16a59c36772166e25bf0d01637d8d77941602b7c109515cec4a908d159c01a912c156a70c7648153a13f7332150aed1901b14dcfdfaf9014b0485940a1484cdde589145a902373c143190b0d301409d0fe1fd13e35272c7b13be166656f139a1e20d2d13776adb1361355fdbf1c51335d7e87451316fa647b812f96632c0212dd1c4551812c21d8111212a86abe015129004c791b1278ec5ce96126322312dd124ea6ebc7a123b7b28a3512299f7870012191460d9b1209da5cc1111fbf1dc6ea11ef5b45c3611e416f464611da2539e3a11d1865de3b11ca3a9e38911c4422f03211bf9d3ac9511bc4be289b11ba4e3dca711b9a45aa4a
  | true, 4 => 0x12eefbfaea112f1d1c6d2f12f68b960ad12fd29a17bc1305ac388d2131013c0dcb131c60b5e43132a93a88ae133aad3ea3a134cae3257b136097517ec1376697ce3f138e25a778d13a7ccd576c13c3601b6e513e0e09d46714004f8d2a61421ae2a6891444fdc0417146a3fa4a7e14917536f3a14ba9fde85714e5c1095f41512da2aaf81541ecb950f1572fa2e3fa15a6040304115db0bb013f161212ab2b0164b1a659b91686244a97516c331bd71c17024417dd417435ca821d17867caf50617cba55f71f1812d7d9b3e185c152c91918a75e51fd118f4b42d8641944178a8261995891a33919e90971f1d1a3e990955e1a9638386651aefe735c811b4ba614f2b1ba974c468b1c09530bf581c6b408af071ccf3cb68641d3546d80951d9d5e0b4921e07813cf201e73af28f4a1ee1e658f711f522522cef1fc469a705a2038b1cf67320aefb4d9b521274399cad21a187f14fd221dc55572d229bf88a342231c1e15222239e323c3d524223104e9c24a81632eed252fdd4784f25b9818072f2644fdd739726d24d004e22761696a66c27f24d3dd392884f25bea12919525e80429af66977812a4728105be2ae08f8a0b92b7b957c7b32c1832168262cb65d3dbd42d560e8e7ee2df73d5bd582e99e0af9fd2f3def4ab4e2fe35fa51cc308a27ee5c231323e0dd0931db97a31fd32862a06b7f3331ea4a61e33decd39e58348cc75bbf8353bccf1e8d35ebd1faafb369cca31a20374ea910891380161d076938b4e76ae2739692c9ad993a1e23de3d73ad3bf771393b89f16ce603c40ab8e3353cf7df71ee53daf7e790d93e6779d02a03f1fc2712c53fd849250914090fe858b54149d2ff2d04202b6d2fce42bb9a1891f43746cc00bc442d1e941f144e59f3c2ed459dde3e70e4655cb021d9470d54d1ab047c46add120487afc3c1d54930f7f0c2849e64ce983c4a9aea03da34b4ebe0ea834c01b7ccb3e4cb3c5f727d4d64d7401b14e14da551ed4ec3bde1d1a4f717092780501de11698e50c8fe239e85172b6777a6521af8db4c752c1b4260bb5366d73f319540a512165a54ac10dd2a7554c059b89b55ea1ea0c0e56864b4eeba57207b28ad657b89dd3d83584ea31c10d58e27af56fd5974157f1e15a036305ed35a905406eaf5b1ad931eec5ba2e36c20f5c2863d27c15cab4bbc45d5d2b8cbd80f5da918a956a5e23e19476f5e9bd9d77005f10f410fb35f8323284015ff25a4f0c5605e8d0400860c7af14b0b612db49fb9361909216c6161f03c408dd624ca83abe662a5cb7bdbc62fb9bd5109634e0f73ef8639d1ce425a63e8bb111d16430e1478f66475873708464b6a4f356d64f432f5ee9652e2a1f366656483b7c6a6597397194e65c645690de65f1a2261cb66194a9d1fe663d3a2fcb6665d6cadf796679de565d366928bd73df66a7724ef9566b88f4c8e766c5e0d009666cf654add466d51ba02a566d70324efe66d51ba02a566cf654add466c5e0d009666b88f4c8e766a7724ef9566928bd73df6679de565d3665d6cadf79663d3a2fcb666194a9d1fe65f1a2261cb65c645690de6597397194e656483b7c6a652e2a1f36664f432f5ee964b6a4f356d647587370846430e1478f663e8bb111d1639d1ce425a634e0f73ef862fb9bd510962a5cb7bdbc624ca83abe661f03c408dd61909216c61612db49fb9360c7af14b0b605e8d040085ff25a4f0c55f8323284015f10f410fb35e9bd9d77005e23e19476f5da918a956a5d2b8cbd80f5cab4bbc45d5c2863d27c15ba2e36c20f5b1ad931eec5a905406eaf5a036305ed35974157f1e158e27af56fd584ea31c10d57b89dd3d8357207b28ad656864b4eeba55ea1ea0c0e554c059b89b54ac10dd2a7540a512165a5366d73f31952c1b4260bb521af8db4c75172b6777a650c8fe239e8501de11698e4f7170927804ec3bde1d1a4e14da551ed4d64d7401b14cb3c5f727d4c01b7ccb3e4b4ebe0ea834a9aea03da349e64ce983c4930f7f0c28487afc3c1d547c46add120470d54d1ab04655cb021d9459dde3e70e44e59f3c2ed442d1e941f143746cc00bc42bb9a1891f4202b6d2fce4149d2ff2d04090fe858b53fd849250913f1fc2712c53e6779d02a03daf7e790d93cf7df71ee53c40ab8e3353b89f16ce603ad3bf771393a1e23de3d739692c9ad9938b4e76ae27380161d0769374ea910891369cca31a2035ebd1faafb353bccf1e8d348cc75bbf833decd39e583331ea4a61e32862a06b7f31db97a31fd31323e0dd09308a27ee5c22fe35fa51cc2f3def4ab4e2e99e0af9fd2df73d5bd582d560e8e7ee2cb65d3dbd42c1832168262b7b957c7b32ae08f8a0b92a4728105be29af66977812919525e8042884f25bea127f24d3dd392761696a66c26d24d004e22644fdd739725b9818072f252fdd4784f24a81632eed24223104e9c239e323c3d5231c1e15222229bf88a342221dc55572d21a187f14fd21274399cad20aefb4d9b52038b1cf6731fc469a705a1f522522cef1ee1e658f711e73af28f4a1e07813cf201d9d5e0b4921d3546d80951ccf3cb68641c6b408af071c09530bf581ba974c468b1b4ba614f2b1aefe735c811a9638386651a3e990955e19e90971f1d1995891a3391944178a82618f4b42d86418a75e51fd1185c152c9191812d7d9b3e17cba55f71f17867caf50617435ca821d17024417dd416c331bd71c1686244a975164b1a659b9161212ab2b015db0bb013f15a604030411572fa2e3fa1541ecb950f1512da2aaf814e5c1095f414ba9fde85714917536f3a146a3fa4a7e1444fdc04171421ae2a68914004f8d2a613e0e09d46713c3601b6e513a7ccd576c138e25a778d1376697ce3f136097517ec134cae3257b133aad3ea3a132a93a88ae131c60b5e43131013c0dcb1305ac388d212fd29a17bc12f68b960ad12f1d1c6d2f12eefbfaea112ee0a1015d
  | _, _ => 0

def F (s : Bool) (h i : Nat) : Nat :=
  if i = 0 then 1000000000000 else (packed s i >>> (44*h)) % 17592186044416
end Sphere4D7Table
end

-- Sphere4D7CoreBase
section
namespace Sphere4D7Core
open Sphere4Packed Sphere4D7Table

abbrev W := ℕ → ℤ
def weights (w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℤ) : W
  | 0 => w0
  | 1 => w1
  | 2 => w2
  | 3 => w3
  | 4 => w4
  | 5 => w5
  | 6 => w6
  | 7 => w7
  | _ => w8

def Q : ℤ := 1000000000000
def bit (b : Bool) : ℤ := if b then 1 else 0
def sign (b : Bool) (k : ℕ) : ℤ := if b && k%2==1 then -1 else 1
def signed (s : Bool) (h i : ℕ) : ℤ := sign s i * (F s h i:ℤ)
def ext (s : Bool) (h i : ℕ) : ℕ := if i ≤ 4 then F s h i else 1
def lim (i : ℕ) : ℕ := if i ≤ 4 then 8000000000000 else 1
def binary (m h : ℕ) := (m >>> h) % 2

def coeff (w : W) (Z : ℕ → ℤ) (a b σ : Bool) (ε K : ℤ) : ℤ :=
  -2*Q*(w 0 * (0 - 7*(1*Z 1 + 3*Z 0)) +
    w 1 * (333*Q - 7*(1*Z 2 + 9*Z 0)) +
    w 2 * (0 - 7*(1*Z 3 + 27*Z 0)) +
    w 3 * (999*Q - 7*(1*Z 4 + 81*Z 0)) +
    w 4 * (111*Z 1 - 7*(3*Z 1 + 3*Z 1)) +
    w 5 * (0 - 7*(3*Z 2 + 9*Z 1)) +
    w 6 * (333*Z 1 - 7*(3*Z 3 + 27*Z 1)) +
    w 7 * (333*Q+74*Z 2 - 7*(9*Z 2 + 9*Z 2))) +
  7*w 8*Q^2*(35*(bit a+bit b)-2*(14-bit σ)) +
  14*ε*Q^2*(35*bit a*bit b-K) -
  490*Q*(|w 0| * 19183178 + |w 1| * 67519766 + |w 2| * 191618155 + |w 3| * 498109463 + |w 4| * 67519766 + |w 5| * 191618155 + |w 6| * 498109463 + |w 7| * 498109463)

def poly (w : W) (Z : ℕ → ℤ) (a b σ : Bool) (ε K : ℤ) : Poly :=
  [(coeff w Z a b σ ε K - 1,5,5),
    (245*w 0*sign a 0*sign b 1,0,1),
    (245*w 0*sign a 1*sign b 0,1,0),
    (245*w 1*sign a 0*sign b 2,0,2),
    (245*w 1*sign a 2*sign b 0,2,0),
    (245*w 2*sign a 0*sign b 3,0,3),
    (245*w 2*sign a 3*sign b 0,3,0),
    (245*w 3*sign a 0*sign b 4,0,4),
    (245*w 3*sign a 4*sign b 0,4,0),
    (490*w 4*sign a 1*sign b 1,1,1),
    (245*w 5*sign a 1*sign b 2,1,2),
    (245*w 5*sign a 2*sign b 1,2,1),
    (245*w 6*sign a 1*sign b 3,1,3),
    (245*w 6*sign a 3*sign b 1,3,1),
    (490*w 7*sign a 2*sign b 2,2,2)]

end Sphere4D7Core
end

-- Sphere4D7Fast
section
namespace Sphere4D7Core
open Sphere4Packed Sphere4D7Table

def spread (w d x : ℕ) : ℕ :=
  let x := (x ||| (x <<< (8*(d-w)))) &&& (((2^(8*w)-1)*((2^(16*d)-1)/(2^(8*d)-1))))
  let x := (x ||| (x <<< (4*(d-w)))) &&& (((2^(4*w)-1)*((2^(16*d)-1)/(2^(4*d)-1))))
  let x := (x ||| (x <<< (2*(d-w)))) &&& (((2^(2*w)-1)*((2^(16*d)-1)/(2^(2*d)-1))))
  let x := (x ||| (x <<< (1*(d-w)))) &&& (((2^(1*w)-1)*((2^(16*d)-1)/(2^(1*d)-1))))
  x

def powers (s : Bool) (h d i : ℕ) : ℕ :=
  if i = 0 then 1000000000000*((2^(16*d)-1)/(2^d-1))
  else if i ≤ 4 then
    let a := packed s i
    spread 44 d (((a ||| (a <<< 16896)) >>> (44*h)) % 2^704)
  else (2^(16*d)-1)/(2^d-1)

def neval (w : W) (Z : ℕ → ℤ) (a b σ : Bool) (ε K : ℤ) (A B : ℕ → ℕ) : ℕ :=
  (-(coeff w Z a b σ ε K - 1)).toNat * (A 5 * B 5) +
    (-(245*w 0*sign a 0*sign b 1)).toNat * (A 0 * B 1) +
    (-(245*w 0*sign a 1*sign b 0)).toNat * (A 1 * B 0) +
    (-(245*w 1*sign a 0*sign b 2)).toNat * (A 0 * B 2) +
    (-(245*w 1*sign a 2*sign b 0)).toNat * (A 2 * B 0) +
    (-(245*w 2*sign a 0*sign b 3)).toNat * (A 0 * B 3) +
    (-(245*w 2*sign a 3*sign b 0)).toNat * (A 3 * B 0) +
    (-(245*w 3*sign a 0*sign b 4)).toNat * (A 0 * B 4) +
    (-(245*w 3*sign a 4*sign b 0)).toNat * (A 4 * B 0) +
    (-(490*w 4*sign a 1*sign b 1)).toNat * (A 1 * B 1) +
    (-(245*w 5*sign a 1*sign b 2)).toNat * (A 1 * B 2) +
    (-(245*w 5*sign a 2*sign b 1)).toNat * (A 2 * B 1) +
    (-(245*w 6*sign a 1*sign b 3)).toNat * (A 1 * B 3) +
    (-(245*w 6*sign a 3*sign b 1)).toNat * (A 3 * B 1) +
    (-(490*w 7*sign a 2*sign b 2)).toNat * (A 2 * B 2)

def peval (w : W) (Z : ℕ → ℤ) (a b σ : Bool) (ε K : ℤ) (A B : ℕ → ℕ) : ℕ :=
  (coeff w Z a b σ ε K - 1).toNat * (A 5 * B 5) +
    (245*w 0*sign a 0*sign b 1).toNat * (A 0 * B 1) +
    (245*w 0*sign a 1*sign b 0).toNat * (A 1 * B 0) +
    (245*w 1*sign a 0*sign b 2).toNat * (A 0 * B 2) +
    (245*w 1*sign a 2*sign b 0).toNat * (A 2 * B 0) +
    (245*w 2*sign a 0*sign b 3).toNat * (A 0 * B 3) +
    (245*w 2*sign a 3*sign b 0).toNat * (A 3 * B 0) +
    (245*w 3*sign a 0*sign b 4).toNat * (A 0 * B 4) +
    (245*w 3*sign a 4*sign b 0).toNat * (A 4 * B 0) +
    (490*w 4*sign a 1*sign b 1).toNat * (A 1 * B 1) +
    (245*w 5*sign a 1*sign b 2).toNat * (A 1 * B 2) +
    (245*w 5*sign a 2*sign b 1).toNat * (A 2 * B 1) +
    (245*w 6*sign a 1*sign b 3).toNat * (A 1 * B 3) +
    (245*w 6*sign a 3*sign b 1).toNat * (A 3 * B 1) +
    (490*w 7*sign a 2*sign b 2).toNat * (A 2 * B 2)

def pad : ℕ := ((2^37120-1)/(2^145-1))*2^144
def diag : ℕ := ((2^39440-1)/(2^2465-1))*2^144

def chunk (a b : Bool) (ma mb j n : ℕ) (pos neg : (ℕ → ℕ) → (ℕ → ℕ) → ℕ) : Bool :=
  let h := fun i => (16*n+i+j)%384
  let l := fun i => 16*n+i
  let A := fun r => powers a (h 0) 2320 r
  let B := fun r => powers b (l 0) 145 r
  let U := pack 2320 16 (fun i => binary ma (h i))
  let V := pack 145 16 (fun i => binary mb (l i))
  let mask := diag &&& (2^144 * (U * V))
  (mask == 0) || ((mask &&& (pad + pos A B - neg A B)) == mask)

def run (a b σ : Bool) (ma mb j : ℕ) (w : W) (ε K : ℤ) : Bool :=
  bound 144 lim lim (poly w (signed σ j) a b σ ε K) &&
  (List.range 24).all (fun n => chunk a b ma mb j n
    (peval w (signed σ j) a b σ ε K) (neval w (signed σ j) a b σ ε K))

def both (a b σ : Bool) (ma mb j : ℕ) (wp wm : W) (cut : ℤ) : Bool :=
  run a b σ ma mb j wp 1000000000 cut &&
  run a b σ ma mb j wm (-1000000000) (cut+1)
def pairOK (σ : Bool) (ma mb j : ℕ) (wp wm : W) (cut : ℤ) : Bool :=
  both false false σ ma ma j wp wm cut &&
  both false true σ ma mb j wp wm cut &&
  both true false σ mb ma j wp wm cut &&
  both true true σ mb mb j wp wm cut
def cellOK (ma mb : ℕ) (σ : Bool) (k : ℕ) (cut : ℤ) (wp wm : W) : Bool :=
  pairOK σ ma mb k wp wm cut && pairOK σ ma mb (k+1) wp wm cut

end Sphere4D7Core
end

-- Sphere4D7StagesData
section
namespace Sphere4D7Stages

open Sphere4D7Core

structure Cell where
  σ : Bool
  k : ℕ
  cut : ℤ
  wp : W
  wm : W

structure Stage where
  oldF : ℕ
  oldT : ℕ
  ma : ℕ
  mb : ℕ
  cells : List Cell

def terminal : Stage := ⟨0,0,0,0,[]⟩
def stageAt (ss : List Stage) (r : ℕ) : Stage := (ss[r]?).getD terminal
def oldBits (s : Stage) (b : Bool) : ℕ := if b then s.oldT else s.oldF
def liveBits (s : Stage) (b : Bool) : ℕ := if b then s.mb else s.ma
def hasBit (x k : ℕ) : Bool := decide (binary x k = 1)

def cellCertified (ma mb : ℕ) (c : Cell) : Bool := cellOK ma mb c.σ c.k c.cut c.wp c.wm

def stageCertified (s : Stage) : Bool := s.cells.all (cellCertified s.ma s.mb)

def allCertified (ss : List Stage) : Bool := ss.all stageCertified

def coveredCell (a b : Stage) (s : Bool) (k : ℕ) : Bool :=
  if hasBit (oldBits a s) k then
    ([k,k+1,384-k,383-k].all (fun j => if j < 384 then hasBit (liveBits a s) j else true)) &&
    (hasBit (oldBits b s) k ||
      a.cells.any (fun c => decide (c.σ = s ∧ c.k = k)))
  else true

def coverageStep (a b : Stage) : Bool :=
  ([false,true].all (fun s => (List.range 192).all (coveredCell a b s)))

def startOK (s : Stage) : Bool :=
  [false,true].all (fun b => (List.range 192).all (hasBit (oldBits s b)))

def coverage (ss : List Stage) : Bool :=
  startOK (stageAt ss 0) &&
    (List.range ss.length).all (fun r => coverageStep (stageAt ss r) (stageAt ss (r+1)))

end Sphere4D7Stages
end

-- Sphere4D7Error
section
open scoped BigOperators

namespace Sphere4D7Error

open Sphere4D7Dual Sphere4Angles Sphere4AlgebraicCell

def Q : ℤ := 1000000000000
def L : Fin 8 → ℤ :=
  ![19183178,67519766,191618155,498109463,67519766,191618155,498109463,498109463]

def bit (b : Bool) : ℤ := if b then 1 else 0
def momConst : Fin 8 → ℤ := ![0,333,0,999,0,0,0,333]
def momCoeff : Fin 8 → ℤ := ![0,0,0,0,111,0,333,74]
def momPow : Fin 8 → ℕ := ![0,0,0,0,1,0,1,2]
def target (Z : ℕ → ℤ) (j : Fin 8) : ℤ :=
  momConst j * Q + momCoeff j * Z (momPow j) -
    7*(3^(Pairs j).1 * Z (Pairs j).2 + 3^(Pairs j).2 * Z (Pairs j).1)

def score (w : D7Weight) (U V Z : ℕ → ℤ) (a b σ : Bool) (ε K : ℤ) : ℤ :=
  (∑ j : Fin 8, w j.castSucc *
    (245*(U (Pairs j).1 * V (Pairs j).2 + U (Pairs j).2 * V (Pairs j).1) - 2*Q*target Z j)) +
  7*w 8*Q^2*(35*(bit a + bit b)-2*(14-bit σ)) +
  14*ε*Q^2*(35*bit a*bit b-K) -
  490*Q*(∑ j : Fin 8, |w j.castSucc| * L j)

noncomputable def margin (w : D7Weight) : ℝ :=
  ∑ j : Fin 8, |(w j.castSucc : ℝ)| * ((L j : ℝ)-10000)/(Q : ℝ)

def Bounded (U : ℕ → ℤ) : Prop := ∀ k ≤ 4, |U k| ≤ 8*Q
def Close (U : ℕ → ℤ) (X : ℝ) : Prop :=
  ∀ k ≤ 4, |(U k : ℝ)-(Q : ℝ)*X^k| ≤ 200

private theorem qis : 0 < (Q : ℝ) := by norm_num [Q]

private theorem pair_bounds (j : Fin 8) : (Pairs j).1 ≤ 4 ∧ (Pairs j).2 ≤ 4 ∧
    momPow j ≤ 4 ∧ 0 ≤ momCoeff j ∧ momCoeff j ≤ 333 := by
  fin_cases j <;> decide

private theorem cast_bit (a : Bool) : (bit a : ℝ) = (negBit a : ℝ) := by
  cases a <;> norm_num [bit,negBit]

private theorem scaled {U : ℕ → ℤ} {X : ℝ} (h : Close U X) {k : ℕ} (hk : k ≤ 4) :
    |(U k : ℝ)/(Q : ℝ)-X^k| ≤ 200/(Q : ℝ) := by
  rw [div_sub' qis.ne', abs_div, abs_of_pos qis]
  exact div_le_div_of_nonneg_right (h k hk) qis.le

private theorem scaled_bdd {U : ℕ → ℤ} (h : Bounded U) {k : ℕ} (hk : k ≤ 4) :
    |(U k : ℝ)/(Q : ℝ)| ≤ 8 := by
  rw [abs_div, abs_of_pos qis, div_le_iff₀ qis]
  exact_mod_cast h k hk

private theorem pow8 {X : ℝ} (hX : |X| ≤ 33/20) {k : ℕ} (hk : k ≤ 4) : |X^k| ≤ 8 := by
  rw [abs_pow]
  calc
    |X|^k ≤ (33/20 : ℝ)^k := pow_le_pow_left₀ (abs_nonneg X) hX _
    _ ≤ (33/20 : ℝ)^4 := pow_le_pow_right₀ (by norm_num) hk
    _ ≤ 8 := by norm_num

private theorem product_err {U V : ℕ → ℤ} {X Y : ℝ}
    (hV : Bounded V) (hU' : Close U X) (hV' : Close V Y) (hX : |X| ≤ 33/20)
    {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4) :
    |((U i : ℝ)/(Q : ℝ))*((V j : ℝ)/(Q : ℝ))-X^i*Y^j| ≤ 3200/(Q : ℝ) := by
  have h1 := mul_le_mul (scaled hU' hi) (scaled_bdd hV hj) (abs_nonneg _)
    (div_nonneg (by norm_num) qis.le)
  have h2 := mul_le_mul (pow8 hX hi) (scaled hV' hj) (abs_nonneg _) (by norm_num)
  calc
    _ = |((U i : ℝ)/(Q : ℝ)-X^i)*((V j : ℝ)/(Q : ℝ)) +
      X^i*((V j : ℝ)/(Q : ℝ)-Y^j)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_mul]
      norm_num [Q] at h1 h2 ⊢
      linarith only [h1,h2]

private theorem moment_formula (j : Fin 8) (T : ℝ) :
    7*(3:ℝ)^((Pairs j).1+(Pairs j).2)*Sphere4Angles.moment 37 7 (T/3) (Pairs j).1 (Pairs j).2
      = (momConst j : ℝ)+(momCoeff j : ℝ)*T^(momPow j) := by
  fin_cases j <;> norm_num [Pairs,momConst,momCoeff,momPow,Sphere4Angles.moment] <;> ring

private theorem power3_bdd (j : Fin 8) :
    (3:ℝ)^(Pairs j).1 ≤ 81 ∧ (3:ℝ)^(Pairs j).2 ≤ 81 := by
  fin_cases j <;> norm_num [Pairs]

private theorem target_err {Z : ℕ → ℤ} {T : ℝ} (hZ : Close Z T) (j : Fin 8) :
    |(target Z j : ℝ)/(Q : ℝ) -
      7*((3:ℝ)^((Pairs j).1+(Pairs j).2)*Sphere4Angles.moment 37 7 (T/3) (Pairs j).1 (Pairs j).2
        - (3:ℝ)^(Pairs j).1*T^(Pairs j).2 - (3:ℝ)^(Pairs j).2*T^(Pairs j).1)|
      ≤ 293400/(Q : ℝ) := by
  let i := (Pairs j).1
  let k := (Pairs j).2
  have hj := pair_bounds j
  have e₁ := scaled hZ hj.2.2.1
  have e₂ := scaled hZ hj.2.1
  have e₃ := scaled hZ hj.1
  have hmc : 0 ≤ (momCoeff j : ℝ) := by exact_mod_cast hj.2.2.2.1
  have hmc' : (momCoeff j : ℝ) ≤ 333 := by exact_mod_cast hj.2.2.2.2
  have h₁ := mul_le_mul hmc' e₁ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 333)
  have h₂ := mul_le_mul (power3_bdd j).1 e₂ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 81)
  have h₃ := mul_le_mul (power3_bdd j).2 e₃ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 81)
  have hm := moment_formula j T
  simp only [target, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_pow]
  have he :
      ((momConst j : ℝ)*(Q : ℝ)+(momCoeff j : ℝ)*(Z (momPow j) : ℝ) -
        7*(3^i*(Z k : ℝ)+3^k*(Z i : ℝ)))/(Q : ℝ) -
      7*((3:ℝ)^(i+k)*Sphere4Angles.moment 37 7 (T/3) i k - 3^i*T^k - 3^k*T^i) =
      (momCoeff j : ℝ)*((Z (momPow j) : ℝ)/(Q : ℝ)-T^(momPow j)) -
      (7*3^i*((Z k : ℝ)/(Q : ℝ)-T^k)+7*3^k*((Z i : ℝ)/(Q : ℝ)-T^i)) := by
    change 7*(3:ℝ)^(i+k)*Sphere4Angles.moment 37 7 (T/3) i k = _ at hm
    rw [mul_sub, mul_sub, ← mul_assoc, hm]
    field_simp [qis.ne']
    ring
  change |((momConst j : ℝ)*(Q : ℝ)+(momCoeff j : ℝ)*(Z (momPow j) : ℝ) -
        7*(3^i*(Z k : ℝ)+3^k*(Z i : ℝ)))/(Q : ℝ) -
      7*((3:ℝ)^(i+k)*Sphere4Angles.moment 37 7 (T/3) i k - 3^i*T^k - 3^k*T^i)| ≤ _
  rw [he]
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  calc
    _ ≤ |(momCoeff j : ℝ)*((Z (momPow j) : ℝ)/(Q : ℝ)-T^(momPow j))| +
       (|7*3^i*((Z k : ℝ)/(Q : ℝ)-T^k)|+|7*3^k*((Z i : ℝ)/(Q : ℝ)-T^i)|) :=
      add_le_add_right (abs_add_le _ _) _
    _ ≤ _ := by
      simp only [abs_mul, abs_of_nonneg hmc, abs_of_nonneg (show (0:ℝ) ≤ 7 by norm_num),
        abs_of_nonneg (show (0:ℝ) ≤ 3^i by positivity),
        abs_of_nonneg (show (0:ℝ) ≤ 3^k by positivity)]
      dsimp only [i,k]
      norm_num [Q] at h₁ h₂ h₃ ⊢
      linarith only [h₁,h₂,h₃]

private noncomputable def intFeature (U V Z : ℕ → ℤ) (j : Fin 8) : ℝ :=
  (((U (Pairs j).1 : ℝ)/(Q : ℝ))*((V (Pairs j).2 : ℝ)/(Q : ℝ))+
    ((U (Pairs j).2 : ℝ)/(Q : ℝ))*((V (Pairs j).1 : ℝ)/(Q : ℝ)))/2 -
    ((target Z j : ℝ)/(Q : ℝ))/245

private theorem feature_err {U V Z : ℕ → ℤ} {X Y T : ℝ} (hV : Bounded V)
    (hx : Close U X) (hy : Close V Y) (ht : Close Z T)
    (hX : |X| ≤ 33/20) (j : Fin 8) :
    |intFeature U V Z j - realFeature X Y T (Pairs j).1 (Pairs j).2| ≤ 10000/(Q : ℝ) := by
  have hh := pair_bounds j
  have h₁ := product_err hV hx hy hX hh.1 hh.2.1
  have h₂ := product_err hV hx hy hX hh.2.1 hh.1
  have h₃ := target_err ht j
  let i := (Pairs j).1
  let k := (Pairs j).2
  let A := (U i : ℝ)/(Q : ℝ)*(V k/(Q : ℝ))-X^i*Y^k
  let B := (U k : ℝ)/(Q : ℝ)*(V i/(Q : ℝ))-X^k*Y^i
  let C' := (target Z j : ℝ)/(Q : ℝ) - 7*((3:ℝ)^(i+k)*Sphere4Angles.moment 37 7 (T/3) i k -
      (3:ℝ)^i*T^k - (3:ℝ)^k*T^i)
  have e : intFeature U V Z j - realFeature X Y T i k = (A+B)/2-C'/245 := by
    dsimp [intFeature,realFeature,A,B,C',i,k]
    ring
  rw [e]
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  simp only [abs_div, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
    abs_of_nonneg (show (0:ℝ) ≤ 245 by norm_num)]
  have hh' : |A+B| ≤ 6400/(Q : ℝ) := (abs_add_le A B).trans (by
    change |A| ≤ _ at h₁
    change |B| ≤ _ at h₂
    norm_num [Q] at h₁ h₂ ⊢
    linarith only [h₁,h₂])
  change |C'| ≤ _ at h₃
  norm_num [Q] at hh' h₃ ⊢
  linarith only [hh',h₃]

private noncomputable def exactPart (w : D7Weight) (a b σ : Bool) (ε K : ℤ) : ℝ :=
  (w 8 : ℝ)*(((negBit a : ℝ)+(negBit b : ℝ))/2-(14-(negBit σ : ℝ))/35) +
  (ε : ℝ)*((negBit a : ℝ)*(negBit b : ℝ)-(K : ℝ)/35)

private theorem score_cast (w : D7Weight) (U V Z : ℕ → ℤ) (a b σ : Bool) (ε K : ℤ) :
    (score w U V Z a b σ ε K : ℝ) =
    490*(Q : ℝ)^2*((∑ j : Fin 8, (w j.castSucc : ℝ)*intFeature U V Z j) +
      exactPart w a b σ ε K - ∑ j : Fin 8, |(w j.castSucc : ℝ)| * (L j : ℝ)/(Q : ℝ)) := by
  simp only [score, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_pow, Int.cast_sum, cast_bit, Int.cast_abs, exactPart]
  have h (j : Fin 8) :
      (w j.castSucc : ℝ) *
          (245*((U (Pairs j).1 : ℝ)*(V (Pairs j).2 : ℝ) +
          (U (Pairs j).2 : ℝ)*(V (Pairs j).1 : ℝ))-2*(Q : ℝ)*(target Z j : ℝ)) =
      490*(Q : ℝ)^2*((w j.castSucc : ℝ)*intFeature U V Z j) := by
    unfold intFeature
    field_simp [qis.ne']
    ring
  have h' (j : Fin 8) :
      490*(Q : ℝ)* (|(w j.castSucc : ℝ)| * (L j : ℝ)) =
      490*(Q : ℝ)^2*(|(w j.castSucc : ℝ)| * (L j : ℝ)/(Q : ℝ)) := by
    field_simp [qis.ne']
  conv_rhs => rw [mul_sub, mul_add]
  simp only [Finset.mul_sum]
  simp only [h,h']
  ring

theorem score_sound (w : D7Weight) (U V Z : ℕ → ℤ) (X Y T : ℝ)
    (a b σ : Bool) (ε K : ℤ) (hV : Bounded V)
    (hx : Close U X) (hy : Close V Y) (ht : Close Z T) (hX : |X| ≤ 33/20)
    (hc : 0 < score w U V Z a b σ ε K) :
    margin w < testReal w X Y T a b σ ε K := by
  have h := (show (0:ℝ) < (score w U V Z a b σ ε K : ℝ) by exact_mod_cast hc)
  rw [score_cast] at h
  have hh := (mul_pos_iff_of_pos_left (show (0:ℝ) < 490*(Q : ℝ)^2 from
    mul_pos (by norm_num) (pow_pos qis 2))).mp h
  have he (j : Fin 8) :
      (w j.castSucc : ℝ)*intFeature U V Z j -
       (w j.castSucc : ℝ)*realFeature X Y T (Pairs j).1 (Pairs j).2 ≤
       |(w j.castSucc : ℝ)| * 10000/(Q : ℝ) := by
    rw [← mul_sub]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      simpa only [mul_div_assoc] using
        mul_le_mul_of_nonneg_left (feature_err hV hx hy ht hX j)
          (abs_nonneg (w j.castSucc : ℝ)))
  have hb := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 8))) => he j)
  rw [Finset.sum_sub_distrib] at hb
  have hm : margin w =
      (∑ j : Fin 8, |(w j.castSucc : ℝ)| * (L j : ℝ)/(Q : ℝ)) -
      (∑ j : Fin 8, |(w j.castSucc : ℝ)| * 10000/(Q : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hm]
  unfold testReal dual
  unfold exactPart at hh
  linarith only [hh,hb]

end Sphere4D7Error
end

-- Sphere4D7CoreScore
section
namespace Sphere4D7Core

open Sphere4D7Dual Sphere4D7Table

def finW (w : W) : D7Weight := fun i => w i.val

theorem eval_score (w : W) (Z : ℕ → ℤ) (a b σ : Bool) (ε K : ℤ) (h l : ℕ) :
    Sphere4Packed.evalInt (ext a h) (ext b l) (poly w Z a b σ ε K) =
      Sphere4D7Error.score (finW w) (signed a h) (signed b l) Z a b σ ε K - 1 := by
  simp only [Sphere4Packed.evalInt, poly, coeff, ext, signed,
    Sphere4D7Error.score, Sphere4D7Error.target, Sphere4D7Error.Q, Sphere4D7Error.L,
    Sphere4D7Error.momPow, Sphere4D7Error.momConst, Sphere4D7Error.momCoeff,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Pairs, finW]
  have he (s : Bool) : Sphere4D7Error.bit s = bit s := rfl
  norm_num [he, Q, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring

theorem ext_le_lim (s : Bool) (h : ℕ)
    (hb : ∀ i ≤ 4, F s h i ≤ 8000000000000) (i : ℕ) :
    ext s h i ≤ lim i := by
  by_cases hi : i ≤ 4
  · simpa only [ext, lim, if_pos hi] using hb i hi
  · simp only [ext, lim, if_neg hi, le_refl]

theorem signed_bounded (s : Bool) (h : ℕ)
    (hb : ∀ i ≤ 4, F s h i ≤ 8000000000000) :
    Sphere4D7Error.Bounded (signed s h) := by
  intro i hi
  have hn : (F s h i : ℤ) ≤ 8000000000000 := by exact_mod_cast hb i hi
  have hs : |sign s i| = 1 := by unfold sign; split <;> norm_num
  rw [signed,abs_mul,hs,one_mul,abs_of_nonneg (Int.natCast_nonneg _)]
  exact hn

theorem signed_eq (s : Bool) (h i : ℕ) :
    signed s h i = (if s then -1 else (1:ℤ))^i*(F s h i : ℤ) := by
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

end Sphere4D7Core
end

-- Sphere4D7Stages
section
namespace Sphere4D7Stages
open Sphere4D7Core Sphere4D7Layers

def mask (s : Stage) : Mask := fun b c => hasBit (oldBits s b) c.val

def Bridge : Prop :=
  ∀ (M : Mask) (ma mb : ℕ) (σ : Bool) (k : Fin 192) (cut : ℤ) (wp wm : W),
    (∀ s h, liveNode M s h → binary (if s then mb else ma) h.val = 1) →
    cellOK ma mb σ k.val cut wp wm = true →
    CellSound M σ k (finW wp) (finW wm) cut

private theorem cover_on {a b : Stage} (hc : coverageStep a b = true)
    (s : Bool) (k : Fin 192) (hk : mask a s k = true) :
    ([k.val,k.val+1,384-k.val,383-k.val].all
      (fun j => if j < 384 then hasBit (liveBits a s) j else true)) = true ∧
    (hasBit (oldBits b s) k.val ||
      a.cells.any (fun c => decide (c.σ = s ∧ c.k = k.val))) = true := by
  have h := List.all_eq_true.mp hc s (by cases s <;> simp)
  have h' := List.all_eq_true.mp h k.val (List.mem_range.mpr k.isLt)
  change hasBit (oldBits a s) k.val = true at hk
  simpa only [coveredCell, hk, if_true, Bool.and_eq_true_iff] using h'

theorem step_sound (bridge : Bridge) (a b : Stage)
    (ha : stageCertified a = true) (hc : coverageStep a b = true) :
    StepSound (mask a) (mask b) := by
  have hl (s : Bool) (h : Fin 384) (hh : liveNode (mask a) s h) :
      binary (liveBits a s) h.val = 1 := by
    obtain ⟨k,hk,hh⟩ := hh
    have hm : h.val ∈ [k.val,k.val+1,384-k.val,383-k.val] := by
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using hh
    have ht := List.all_eq_true.mp (cover_on hc s k hk).1 h.val hm
    simpa only [if_pos h.isLt,hasBit,decide_eq_true_eq] using ht
  intro s k old new
  have he := (cover_on hc s k old).2
  change hasBit (oldBits b s) k.val = false at new
  rw [new, Bool.false_or] at he
  obtain ⟨c,hc',hck⟩ := List.any_eq_true.mp he
  have hck' : c.σ = s ∧ c.k = k.val := of_decide_eq_true hck
  have hok := List.all_eq_true.mp ha c hc'
  unfold cellCertified at hok
  rw [hck'.1,hck'.2] at hok
  exact ⟨finW c.wp,finW c.wm,c.cut,bridge (mask a) a.ma a.mb s k c.cut c.wp c.wm hl hok⟩

theorem chain_sound (ss : List Stage) (bridge : Bridge)
    (ac : allCertified ss = true) (cv : coverage ss = true) :
    ∃ (M : ℕ → Mask) (L : ℕ),
      (∀ b c, M 0 b c = true) ∧ (∀ b c, M L b c = false) ∧
      ∀ r < L, StepSound (M r) (M (r+1)) := by
  obtain ⟨hst,hsteps⟩ := Bool.and_eq_true_iff.mp cv
  refine ⟨fun r => mask (stageAt ss r),ss.length,?_,?_,?_⟩
  · intro b k
    have h := List.all_eq_true.mp hst b (by cases b <;> simp)
    exact List.all_eq_true.mp h k.val (List.mem_range.mpr k.isLt)
  · intro b k
    have h : stageAt ss ss.length = terminal := by
      simp [stageAt]
    change mask (stageAt ss ss.length) b k = false
    rw [h]
    cases b <;> simp [mask,oldBits,terminal,hasBit,binary,Nat.zero_shiftRight]
  · intro r hr
    have he : stageAt ss r = ss[r]'hr := by simp [stageAt, List.getElem?_eq_getElem hr]
    have ha : stageCertified (stageAt ss r) = true := by
      rw [he]
      exact List.all_eq_true.mp ac _ (List.getElem_mem hr)
    have hc : coverageStep (stageAt ss r) (stageAt ss (r+1)) = true :=
      List.all_eq_true.mp hsteps r (List.mem_range.mpr hr)
    exact step_sound bridge _ _ ha hc

end Sphere4D7Stages
end

-- Sphere4Rotate
section
namespace Sphere4Rotate
open Sphere4AlgebraicCell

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

private theorem sqrt_bound {L U x : ℝ}
    (hl : 0≤ L) (hu : 0≤ U) (hL : L^2≤ x) (hU : x≤ U^2) :
    L≤ Real.sqrt x ∧ Real.sqrt x≤ U := by
  have hx : 0≤ x := (sq_nonneg _).trans hL
  have hh := Real.sq_sqrt hx
  exact ⟨(sq_le_sq₀ hl (Real.sqrt_nonneg _)).mp (hh.symm ▸ hL),
    (sq_le_sq₀ (Real.sqrt_nonneg _) hu).mp (hh.symm ▸ hU)⟩

noncomputable def δ : ℝ := Real.pi/160
def baseC : IB := ⟨999807240482064856389805,999807240482064856389808⟩
def baseS : IB := ⟨19633692460628302085277,19633692460628302085678⟩

theorem baseCos_bound : baseC.valid (Real.cos δ) := by
  have hrt : (2236067977499789696409172:ℝ)/(Q:ℝ) ≤ Real.sqrt 5 ∧
      Real.sqrt 5 ≤ (2236067977499789696409175:ℝ)/(Q:ℝ) :=
    sqrt_bound (by norm_num [Q]) (by norm_num [Q]) (by norm_num [Q]) (by norm_num [Q])
  have h5 : (809016994374947424102292:ℝ)/(Q:ℝ) ≤ Real.cos (Real.pi/5) ∧
      Real.cos (Real.pi/5) ≤ (809016994374947424102295:ℝ)/(Q:ℝ) := by
    rw [Real.cos_pi_div_five]
    constructor <;> norm_num [Q] at * <;> linarith only [hrt.1,hrt.2]
  have hhalf (m : ℝ) (hm : 1≤ m) : Real.cos (Real.pi/(2*m)) =
      Real.sqrt ((1+Real.cos (Real.pi/m))/2) := by
    have hp : 0< Real.pi := Real.pi_pos
    have hm0 : 0< m := by linarith
    have h₁ : -(Real.pi) ≤ Real.pi/m := by
      have hz : 0 ≤ Real.pi/m := by positivity
      linarith
    have h₂ : Real.pi/m ≤ Real.pi := (div_le_iff₀ hm0).2 (by nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hm)])
    rw [show Real.pi/(2*m)=(Real.pi/m)/2 by ring,Real.cos_half h₁ h₂]
  have h10 : (951056516295153572116438:ℝ)/(Q:ℝ) ≤ Real.cos (Real.pi/10) ∧
      Real.cos (Real.pi/10) ≤ (951056516295153572116441:ℝ)/(Q:ℝ) := by
    rw [show (10:ℝ)=2*5 by norm_num,hhalf 5 (by norm_num)]
    apply sqrt_bound (by norm_num [Q]) (by norm_num [Q])
    · simpa [Q] using (show ((951056516295153572116438:ℝ)/(Q:ℝ))^2 ≤ (1+Real.cos (Real.pi/5))/2 by
        norm_num [Q] at *; linarith only [h5.1])
    · simpa [Q] using (show (1+Real.cos (Real.pi/5))/2 ≤ ((951056516295153572116441:ℝ)/(Q:ℝ))^2 by
        norm_num [Q] at *; linarith only [h5.2])
  have h20 : (987688340595137726190039:ℝ)/(Q:ℝ) ≤ Real.cos (Real.pi/20) ∧
      Real.cos (Real.pi/20) ≤ (987688340595137726190042:ℝ)/(Q:ℝ) := by
    rw [show (20:ℝ)=2*10 by norm_num,hhalf 10 (by norm_num)]
    apply sqrt_bound (by norm_num [Q]) (by norm_num [Q])
    · simpa [Q] using (show ((987688340595137726190039:ℝ)/(Q:ℝ))^2 ≤ (1+Real.cos (Real.pi/10))/2 by
        norm_num [Q] at *; linarith only [h10.1])
    · simpa [Q] using (show (1+Real.cos (Real.pi/10))/2 ≤ ((987688340595137726190042:ℝ)/(Q:ℝ))^2 by
        norm_num [Q] at *; linarith only [h10.2])
  have h40 : (996917333733127976197772:ℝ)/(Q:ℝ) ≤ Real.cos (Real.pi/40) ∧
      Real.cos (Real.pi/40) ≤ (996917333733127976197775:ℝ)/(Q:ℝ) := by
    rw [show (40:ℝ)=2*20 by norm_num,hhalf 20 (by norm_num)]
    apply sqrt_bound (by norm_num [Q]) (by norm_num [Q])
    · simpa [Q] using (show ((996917333733127976197772:ℝ)/(Q:ℝ))^2 ≤ (1+Real.cos (Real.pi/20))/2 by
        norm_num [Q] at *; linarith only [h20.1])
    · simpa [Q] using (show (1+Real.cos (Real.pi/20))/2 ≤ ((996917333733127976197775:ℝ)/(Q:ℝ))^2 by
        norm_num [Q] at *; linarith only [h20.2])
  have h80 : (999229036240722934737125:ℝ)/(Q:ℝ) ≤ Real.cos (Real.pi/80) ∧
      Real.cos (Real.pi/80) ≤ (999229036240722934737128:ℝ)/(Q:ℝ) := by
    rw [show (80:ℝ)=2*40 by norm_num,hhalf 40 (by norm_num)]
    apply sqrt_bound (by norm_num [Q]) (by norm_num [Q])
    · simpa [Q] using (show ((999229036240722934737125:ℝ)/(Q:ℝ))^2 ≤ (1+Real.cos (Real.pi/40))/2 by
        norm_num [Q] at *; linarith only [h40.1])
    · simpa [Q] using (show (1+Real.cos (Real.pi/40))/2 ≤ ((999229036240722934737128:ℝ)/(Q:ℝ))^2 by
        norm_num [Q] at *; linarith only [h40.2])
  have h160 : (999807240482064856389805:ℝ)/(Q:ℝ) ≤ Real.cos (Real.pi/160) ∧
      Real.cos (Real.pi/160) ≤ (999807240482064856389808:ℝ)/(Q:ℝ) := by
    rw [show (160:ℝ)=2*80 by norm_num,hhalf 80 (by norm_num)]
    apply sqrt_bound (by norm_num [Q]) (by norm_num [Q])
    · simpa [Q] using (show ((999807240482064856389805:ℝ)/(Q:ℝ))^2 ≤ (1+Real.cos (Real.pi/80))/2 by
        norm_num [Q] at *; linarith only [h80.1])
    · simpa [Q] using (show (1+Real.cos (Real.pi/80))/2 ≤ ((999807240482064856389808:ℝ)/(Q:ℝ))^2 by
        norm_num [Q] at *; linarith only [h80.2])
  simpa [baseC,IB.valid,δ] using h160

theorem baseSin_bound : baseS.valid (Real.sin δ) := by
  have h := baseCos_bound
  have hc : (999807240482064856389805:ℝ)/(Q:ℝ) ≤ Real.cos δ ∧
      Real.cos δ ≤ (999807240482064856389808:ℝ)/(Q:ℝ) := by simpa [baseC,IB.valid] using h
  have hsn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi
    (by unfold δ; positivity) (by unfold δ; linarith [Real.pi_pos])
  have hE : Real.sqrt (1-(Real.cos δ)^2)=Real.sin δ := by
    rw [show 1-(Real.cos δ)^2=(Real.sin δ)^2 by linarith [Real.sin_sq_add_cos_sq δ],
      Real.sqrt_sq hsn]
  rw [← hE]
  have hL0 : (0:ℝ) ≤ (999807240482064856389805:ℝ)/(Q:ℝ) := by norm_num [Q]
  have h1 := (sq_le_sq₀ hL0 (hL0.trans hc.1)).2 hc.1
  have h2 := (sq_le_sq₀ (hL0.trans hc.1) (hL0.trans (hc.1.trans hc.2))).2 hc.2
  change (19633692460628302085277:ℝ)/(Q:ℝ) ≤ _ ∧ _ ≤ (19633692460628302085678:ℝ)/(Q:ℝ)
  apply sqrt_bound (by norm_num [Q]) (by norm_num [Q])
  · norm_num [Q] at h2 ⊢; linarith only [h2]
  · norm_num [Q] at h1 ⊢; linarith only [h1]

def rotate : ℕ → IB × IB
  | 0 => (⟨Q,Q⟩,⟨0,0⟩)
  | n+1 =>
    let z := rotate n
    (sub (mul z.1 baseC) (mul z.2 baseS),add (mul z.2 baseC) (mul z.1 baseS))

theorem rotate_correct (k : ℕ) :
    (rotate k).1.valid (Real.cos (k*δ)) ∧ (rotate k).2.valid (Real.sin (k*δ)) := by
  induction k with
  | zero => norm_num [rotate,IB.valid,Q]
  | succ k ih =>
    have h : ((k+1:ℕ):ℝ)*δ=(k:ℝ)*δ+δ := by push_cast; ring
    simp only [rotate,h,Real.cos_add,Real.sin_add]
    exact ⟨sub_ok (mul_ok ih.1 baseCos_bound) (mul_ok ih.2 baseSin_bound),
      add_ok (mul_ok ih.2 baseCos_bound) (mul_ok ih.1 baseSin_bound)⟩

noncomputable def δ192 : ℝ := Real.pi/192
def baseC192 : IB := ⟨999866137909561782862746,999866137909561782862749⟩
def baseS192 : IB := ⟨16361731626486781642771,16361731626486781643172⟩

theorem baseCos192_bound : baseC192.valid (Real.cos δ192) := by
  have h3 : (500000000000000000000000:ℝ)/(Q:ℝ) ≤ Real.cos (Real.pi/3) ∧
      Real.cos (Real.pi/3) ≤ (500000000000000000000000:ℝ)/(Q:ℝ) := by
    rw [Real.cos_pi_div_three]
    norm_num [Q]
  have hhalf (m : ℝ) (hm : 1≤ m) : Real.cos (Real.pi/(2*m)) =
      Real.sqrt ((1+Real.cos (Real.pi/m))/2) := by
    have hp : 0< Real.pi := Real.pi_pos
    have hm0 : 0< m := by linarith
    have h₁ : -(Real.pi) ≤ Real.pi/m := by
      have hz : 0 ≤ Real.pi/m := by positivity
      linarith
    have h₂ : Real.pi/m ≤ Real.pi := (div_le_iff₀ hm0).2 (by nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hm)])
    rw [show Real.pi/(2*m)=(Real.pi/m)/2 by ring,Real.cos_half h₁ h₂]
  have h6 : (866025403784438646763722:ℝ)/(Q:ℝ) ≤ Real.cos (Real.pi/6) ∧
      Real.cos (Real.pi/6) ≤ (866025403784438646763725:ℝ)/(Q:ℝ) := by
    rw [show (6:ℝ)=2*3 by norm_num,hhalf 3 (by norm_num)]
    apply sqrt_bound (by norm_num [Q]) (by norm_num [Q])
    · simpa [Q] using (show ((866025403784438646763722:ℝ)/(Q:ℝ))^2 ≤ (1+Real.cos (Real.pi/3))/2 by
        norm_num [Q] at * <;> linarith only [h3.1])
    · simpa [Q] using (show (1+Real.cos (Real.pi/3))/2 ≤ ((866025403784438646763725:ℝ)/(Q:ℝ))^2 by
        norm_num [Q] at * <;> linarith only [h3.2])
  have h12 : (965925826289068286749742:ℝ)/(Q:ℝ) ≤ Real.cos (Real.pi/12) ∧
      Real.cos (Real.pi/12) ≤ (965925826289068286749745:ℝ)/(Q:ℝ) := by
    rw [show (12:ℝ)=2*6 by norm_num,hhalf 6 (by norm_num)]
    apply sqrt_bound (by norm_num [Q]) (by norm_num [Q])
    · simpa [Q] using (show ((965925826289068286749742:ℝ)/(Q:ℝ))^2 ≤ (1+Real.cos (Real.pi/6))/2 by
        norm_num [Q] at *; linarith only [h6.1])
    · simpa [Q] using (show (1+Real.cos (Real.pi/6))/2 ≤ ((965925826289068286749745:ℝ)/(Q:ℝ))^2 by
        norm_num [Q] at *; linarith only [h6.2])
  have h24 : (991444861373810411144556:ℝ)/(Q:ℝ) ≤ Real.cos (Real.pi/24) ∧
      Real.cos (Real.pi/24) ≤ (991444861373810411144559:ℝ)/(Q:ℝ) := by
    rw [show (24:ℝ)=2*12 by norm_num,hhalf 12 (by norm_num)]
    apply sqrt_bound (by norm_num [Q]) (by norm_num [Q])
    · simpa [Q] using (show ((991444861373810411144556:ℝ)/(Q:ℝ))^2 ≤ (1+Real.cos (Real.pi/12))/2 by
        norm_num [Q] at *; linarith only [h12.1])
    · simpa [Q] using (show (1+Real.cos (Real.pi/12))/2 ≤ ((991444861373810411144559:ℝ)/(Q:ℝ))^2 by
        norm_num [Q] at *; linarith only [h12.2])
  have h48 : (997858923238603506738068:ℝ)/(Q:ℝ) ≤ Real.cos (Real.pi/48) ∧
      Real.cos (Real.pi/48) ≤ (997858923238603506738071:ℝ)/(Q:ℝ) := by
    rw [show (48:ℝ)=2*24 by norm_num,hhalf 24 (by norm_num)]
    apply sqrt_bound (by norm_num [Q]) (by norm_num [Q])
    · simpa [Q] using (show ((997858923238603506738068:ℝ)/(Q:ℝ))^2 ≤ (1+Real.cos (Real.pi/24))/2 by
        norm_num [Q] at *; linarith only [h24.1])
    · simpa [Q] using (show (1+Real.cos (Real.pi/24))/2 ≤ ((997858923238603506738071:ℝ)/(Q:ℝ))^2 by
        norm_num [Q] at *; linarith only [h24.2])
  have h96 : (999464587476365644429835:ℝ)/(Q:ℝ) ≤ Real.cos (Real.pi/96) ∧
      Real.cos (Real.pi/96) ≤ (999464587476365644429838:ℝ)/(Q:ℝ) := by
    rw [show (96:ℝ)=2*48 by norm_num,hhalf 48 (by norm_num)]
    apply sqrt_bound (by norm_num [Q]) (by norm_num [Q])
    · simpa [Q] using (show ((999464587476365644429835:ℝ)/(Q:ℝ))^2 ≤ (1+Real.cos (Real.pi/48))/2 by
        norm_num [Q] at *; linarith only [h48.1])
    · simpa [Q] using (show (1+Real.cos (Real.pi/48))/2 ≤ ((999464587476365644429838:ℝ)/(Q:ℝ))^2 by
        norm_num [Q] at *; linarith only [h48.2])
  have h192 : (999866137909561782862746:ℝ)/(Q:ℝ) ≤ Real.cos (Real.pi/192) ∧
      Real.cos (Real.pi/192) ≤ (999866137909561782862749:ℝ)/(Q:ℝ) := by
    rw [show (192:ℝ)=2*96 by norm_num,hhalf 96 (by norm_num)]
    apply sqrt_bound (by norm_num [Q]) (by norm_num [Q])
    · simpa [Q] using (show ((999866137909561782862746:ℝ)/(Q:ℝ))^2 ≤ (1+Real.cos (Real.pi/96))/2 by
        norm_num [Q] at *; linarith only [h96.1])
    · simpa [Q] using (show (1+Real.cos (Real.pi/96))/2 ≤ ((999866137909561782862749:ℝ)/(Q:ℝ))^2 by
        norm_num [Q] at *; linarith only [h96.2])
  simpa [baseC192,IB.valid,δ192] using h192

theorem baseSin192_bound : baseS192.valid (Real.sin δ192) := by
  have hc : (999866137909561782862746:ℝ)/(Q:ℝ) ≤ Real.cos δ192 ∧
      Real.cos δ192 ≤ (999866137909561782862749:ℝ)/(Q:ℝ) := by simpa [baseC192,IB.valid] using baseCos192_bound
  have hsn : 0 ≤ Real.sin δ192 := Real.sin_nonneg_of_nonneg_of_le_pi
    (by unfold δ192; positivity) (by unfold δ192; linarith [Real.pi_pos])
  have hE : Real.sqrt (1-(Real.cos δ192)^2)=Real.sin δ192 := by
    rw [show 1-(Real.cos δ192)^2=(Real.sin δ192)^2 by linarith [Real.sin_sq_add_cos_sq δ192],
      Real.sqrt_sq hsn]
  rw [← hE]
  have hL0 : (0:ℝ) ≤ (999866137909561782862746:ℝ)/(Q:ℝ) := by norm_num [Q]
  have h1 := (sq_le_sq₀ hL0 (hL0.trans hc.1)).2 hc.1
  have h2 := (sq_le_sq₀ (hL0.trans hc.1) (hL0.trans (hc.1.trans hc.2))).2 hc.2
  change (16361731626486781642771:ℝ)/(Q:ℝ) ≤ _ ∧ _ ≤ (16361731626486781643172:ℝ)/(Q:ℝ)
  apply sqrt_bound (by norm_num [Q]) (by norm_num [Q])
  · norm_num [Q] at h2 ⊢; linarith only [h2]
  · norm_num [Q] at h1 ⊢; linarith only [h1]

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

theorem rotateGrid192_correct (n : ℕ) :
    (rotateFor baseC192 baseS192 n).1.valid (Real.cos (n*δ192)) ∧
      (rotateFor baseC192 baseS192 n).2.valid (Real.sin (n*δ192)) :=
  rotateFor_correct baseCos192_bound baseSin192_bound n

theorem rotateGrid192_compatible (W : ℕ → IB×IB) (N : ℕ)
    (h0 : W 0 = rotateInit)
    (hs : ∀ n< N, W (n+1) = rotateStep baseC192 baseS192 (W n)) :
    ∀ n≤ N, (W n).1.valid (Real.cos (n*δ192)) ∧ (W n).2.valid (Real.sin (n*δ192)) := by
  intro n hn
  induction n with
  | zero => simpa [h0] using rotateInit_correct
  | succ n ih =>
    rw [hs n (by omega)]
    have h : ((n+1:ℕ):ℝ)*δ192=(n:ℝ)*δ192+δ192 := by push_cast; ring
    rw [h]
    exact rotateStep_correct baseCos192_bound baseSin192_bound (ih (by omega)).1 (ih (by omega)).2

end Sphere4Rotate
end

-- Sphere4D7PowerCore
section
namespace Sphere4D7PowerTable
open Sphere4Rotate Sphere4AlgebraicCell

def valueQ : ℕ := 1000000000000

def translate (a b : ℤ) : IB := ⟨a*Q/b,-(-(a*Q)/b)⟩

def root (a : IB) : IB :=
  ⟨(Nat.sqrt (Int.toNat (a.l*Q)):ℤ), (Nat.sqrt (Int.toNat (a.u*Q)):ℤ)+1⟩

def rootOK (a : IB) : Prop :=
  0 ≤ (root a).l ∧ 0 ≤ (root a).u ∧ (root a).l^2 ≤ a.l*Q ∧ a.u*Q ≤ (root a).u^2

instance (a : IB) : Decidable (rootOK a) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def radix (c : IB) : IB := sub (translate 10 1) (mul (translate 36 7) c)

def magnitude (s : Bool) (c : IB) : IB :=
  mul (translate 1 3) (add (root (radix c)) (translate (if s then 1 else -1) 1))

def pw (a : IB) : ℕ → IB
  | 0 => translate 1 1
  | n+1 => mul (pw a n) a

def NumericCheck (F : Bool → ℕ → ℕ → ℕ) (W : ℕ → IB×IB)
    (s : Bool) (h i : ℕ) : Prop :=
  let B := pw (magnitude s (W h).1) i
  rootOK (radix (W h).1) ∧
  (F s h i : ℤ)*1000000000000 - 200*1000000000000 ≤ B.l ∧
  B.u ≤ (F s h i : ℤ)*1000000000000 + 200*1000000000000 ∧
  F s h i ≤ 8*valueQ ∧ (i=0 → F s h i=valueQ)

instance (F : Bool → ℕ → ℕ → ℕ) (W : ℕ → IB×IB) (s : Bool) (h i : ℕ) :
    Decidable (NumericCheck F W s h i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

end Sphere4D7PowerTable
end

-- Sphere4D7RotationDataCore
section
namespace Sphere4D7RotationData
open Sphere4Rotate Sphere4D7PowerTable Sphere4AlgebraicCell
def P0 : ℕ := 0x27b3f11b6b8c34da137b727b294d150146c194188627b0507052f55e63e672d27ad24203b4349903cba227a91018b57c92de82ff527a414a14fb8f2d19d107279e321174c1fbc59135f279768d06615514fe559e278fb95534d0f988f8b3327872426b98a44695b456277da9db8b0fd8698695e27734b19f417868becd2127680897e7d89ae7c85fa275be31af59371ad2144a274edb783b072b6ed4b042740f29455d66e44c2cff2732296353dc340d56ad5272280e8a271b8b91ad942711fa36fca6ae1bb519127009670586ced3a2d71926ee56c5d2b8ef758d66126db3c779a986c41682e526c748d4db408a4e7ab0826b27d3ba51525310a7d6269cdb18d5aaba8fbfebc268663e7fec4a3d12c940266f19334c51530aca8b22656fc9369665ba2c98b8263e0faf643e20a53f7d72624543c9139143c157092609cbfe6ce485061f33025ee78c67d09073402c0c25d25c7430c29857c095a25b578f4bfa4adb4a3cfc2597d04307ec6d97f8dca257964676bc364d5fda3b255a3777ad9519f0ebecd253a4b96cb79efb0a622c2519a2f4d9b9d907525af24f83fcedc697008f585224d6246ea0241178d19cd24b3532a91e5adfdd188c248fce659607116e9b152246b988ede5f6fd4e56572446b421bf8e16c565f9e242123a5856f307500e3923fae9ad46be948be678723d408d7b7ebb11ae9abf23ac83cefd21a445a1b4723845d487b86ad2bdf03b235b9804a9b6285da9be0233236cedf7859ad7578e23083c7d24bb528385b3122ddabefffd050eabe9c722b2881242f1006968e2e2286d3d8d9101256e3c47225a924291f8afc101416222dc657edc05317fba922200732ae78ea3bdc4e5821d29bd6bfbef93c0e0ff21a4437fc55f374b049e421756d531f0fbef899c2721461c8693483c2474e0f2116545850052126b41fe20e6180eb1e1acd69b82820b56af80aa2614195c602084506a6733db39c0fc92052cbc355220474ff08d2020e067a78ba3417fbcf1fee91c33b9653da545bc1fbbe348bc670025344631f88d87166a2f319974f31f5574bccb7dad4016fc21f21bbb09357a79f154fc1eedb0d83ff23a066b0cb1eb957c4ee3ce0fed30d31e84b40d17c026aa6be5e1e4fc94c53aa78a1811a81e1a9b2317833b49636ef1de52d3677887149fb33d1daf832fe6bb53a183e3c1d79a0bcf6a03c641f44e1d43898f16b64b76460f11d0d415b53ab3185309c11cd6cbda164f9226cc7f71ca02cc6e2507263627011c6967e014ba2cf56676d1c3280e6a2496947c3ef91bfb7b9dd58e95a80e16e1bc45bcb0ce86840187fd1b8d25357859ed39622e21b55dba5d740aaec40f091b1e82e635ef672cad1941ae71ec1ab321aa6c97ed1aafb30415bfa0cda7d5c1a784379d99db41f3a86a1a40d3ef9d7bc770cd2a71a09683208094d97ab5a119d2040d7d4c0111c77e1199aab4ddbfabd52334b1196361be3ae17b0511976192c2b28a652fffe5ab5518f50b55ddacd2966473818be060d10f1fef6add5c18871f139e813b490a6ef18505a2cd0eaf5db0d7b91819bb199cebd617a257817e345985f9036b93d0b817acfd649c851cc8264e61776e636bc9b2bda4bb38174103c3cc80149ce594b170b59bd3bb2f6f46ca9a16d5ebd09bb82cf502b8516a0bda75f90ef9ce33b4166bd2e69b7b4193f682f16372f2ec4fe873f8d5321602d61b73492e37f32f715cecb431fe3c09f46ac6159b1236e7bdbafe42a401567ae824c987524bfd8c1534a3aaf6d46819204d51501f53077a51463fd86c14cfa68c0bafc4fccf57e149dbb305e1963c94d217146c36894c078d0488261143b1bfba89906fcb037a140a6ee50159bb67a738a13da329b633647178b3b013aa6a6d1ff32c19c6fbc137b19a0942ba9459e7de134c4373eddc30f32fe75131deb1cf37c6f02229c212f013c8cbacc48067ce312c2c09bc57b15262cf2e1295f4b12142b87d232371269b31ada2b55e73c496123dfee1704a67d4b2b3e1212db03b36b17535862d11e84a768e8015ba8c94011be5024d3c30e9097f501194eeef09853fe05eb56116c29ab37b4bb122453811440324b619c3f85c64a111c7e1bfb4fb7230f0c810f59d466c7cd3b20cbcb10cf634e2dcc37c8ecab310a9d2d1f3ad517881cb01084ee64d4dbf868fc71b1060b88e1d3456cf40b00103d33c92155ba400405b101a6285131756c4fd95e0ff84724d6d1f834d32c40fd6e3fed9818f366faf30fb63b5ce7c1788d1519b0f964f7c05a64e4cc85b10f77228c47780367af8850f58b6b0ab4efaa5ad0bb0f3b0dfef396ba88faaca0f1e2a7f8278cfe5d65210f020e2d363261098c6900ee6baf54656e337680ef0ecc32b72202540169bf40eb277444efd4798377560e998a6049d50c9aa4fef0e816dc066ea15329b6ae0e6a230bb476c46c30a110e53abdadd90adad945b50e3e09b80e26430c40ade0e293e1ed7faddeec730a0e154a7c18a2fbfbd039b0e02302de08278c7a15930deff0835ace7b02f774c0dde8cbcb694ba2165c370dce060b10c9af83f5c7d0dbe5d905f5f342faf8620daf945f5d64f9f838c2f0da1ab7b78343cce1c0e60d94a3d8bda7f68fc47170d887e5bcb62cd551218c0d7d3bd9bf23e1b0e232e0d72dd18282b8fd33cc510d6962ccf9b123d35c3420d60cd9e7e6a6eb3b2acc0d591e234d2616ecb9b370d5254e23e796c77014b00d4c72526382756ae8a980d4776dafdbed55df5b830d4362d377f81eac2ebea0d403683604609d87789f0d3df2226326fc230eba50d3c95d847af33622ece30d3c21bcecceda0fd7b180d3c95d847af3362301ed0d3df2226326fc23115c10d403683604609d87b7d60d4362d377f81eac340480d4776dafdbed55dfc5140d4c72526382756af09690d5254e23e796c770a8cf0d591e234d2616ecc44b40d60cd9e7e6a6eb3be9b90d6962ccf9b123d3697b30d72dd18282b8fd34b65a0d7d3bd9bf23e1b0f22e50d887e5bcb62cd55237090d94a3d8bda7f68fd72720da1ab7b78343cce302380daf945f5d64f9f84e3940dbe5d905f5f342fc65f70dce060b10c9af840e0620dde8cbcb694ba217f68b0deff0835ace7b03128300e02302de08278c7bdd2b0e154a7c18a2fbfbee20a0e293e1ed7faddeee68770e3e09b80e26430c617710e53abdadd90adadb69970e6a230bb476c46c5456c0e816dc066ea1532c09ad0e998a6049d50c9acbabf0eb277444efd47985fa270ecc32b722025401936f50ee6baf54656e337934520f020e2d36326109b92890f1e2a7f8278cfe6049e50f3b0dfef396ba892a8900f58b6b0ab4efaa5de7ba0f77228c47780367e28f70f964f7c05a64e4cfcfd20fb63b5ce7c1788d4b5a80fd6e3fed9818f36a792b0ff84724d6d1f8350cb68101a6285131756c538cb0103d33c92155ba4040e9f1060b88e1d3456cf7f47c1084ee64d4dbf8693cc1610a9d2d1f3ad5178c3d7310cf634e2dcc37c93078910f59d466c7cd3b252501111c7e1bfb4fb723566ac11440324b619c3f8a592c116c29ab37b4bb126f56b1194eeef09853fe0ab92e11be5024d3c30e90e6b2111e84a768e8015badd3631212db03b36b1753aaefb123dfee1704a67d5073141269b31ada2b55e792bd11295f4b12142b87d7b93712c2c09bc57b15268765412f013c8cbacc480c4493131deb1cf37c6f0281263134c4373eddc30f39086e137b19a0942ba9460139a13aa6a6d1ff32c1a2bda613da329b63364717f2436140a6ee50159bb681071d143b1bfba89906fd1ba8c146c36894c078d04f5d68149dbb305e1963c9bd18b14cfa68c0bafc4fd419d71501f53077a51464722261534a3aaf6d468199746f1567ae824c98752539386159b1236e7bdbafebe71e15cecb431fe3c09fc4f0d1602d61b73492e3873f3016372f2ec4fe8740109e7166bd2e69b7b41947c5ed16a0bda75f90ef9d6bb0b16d5ebd09bb82cf58dd08170b59bd3bb2f6f4fa6df174103c3cc80149d760ea1776e636bc9b2bdadeecc17acfd649c851cc8bc50c17e345985f9036b9d5e111819bb199cebd6183e0a818505a2cd0eaf5dbac16618871f139e813b49abfc218be060d10f1fef75260218f50b55ddacd2970c060192c2b28a652ffff055b2196361be3ae17b05bf5be199aab4ddbfabd52e439c19d2040d7d4c01127ba2c1a09683208094d9862c0a1a40d3ef9d7bc77187df01a784379d99db41ff895a1aafb30415bfa0ce694bc1ae71ec1ab321aa78e68b1b1e82e635ef672d758411b55dba5d740aaed0ce991b8d25357859ed3a31c2e1bc45bcb0ce86840ebbe11bfb7b9dd58e95a8e50c91c3280e6a24969489eaad1c6967e014ba2cf6450621ca02cc6e250726444e221cd6cbda164f9227b2e331d0d415b53ab31861b00c1d43898f16b64b77348411d79a0bcf6a03c6511da01daf832fe6bb53a27aa8f1de52d367788714af63961e1a9b2317833b4a62c561e4fc94c53aa78a284d2a1e84b40d17c026ab7410d1eb957c4ee3ce0ffdfbc61eedb0d83ff23a077c51d1f21bbb09357a7a02b3cc1f5574bccb7dad4131a351f88d87166a2f31ab6c321fbbe348bc6700265899c1fee91c33b9653db7da232020e067a78ba342ae09c2052cbc355220476326ff2084506a6733db3af992420b56af80aa26142d39ec20e6180eb1e1acd7deb342116545850052127fcbde21461c8693483c25c301c21756d531f0fbef9ed7c021a4437fc55f374c5e06d21d29bd6bfbef93d6d3e42200732ae78ea3bf29f0a222dc657edc0531966a89225a924291f8afc2724cf2286d3d8d91012585af4522b2881242f1006ae64fc22ddabefffd050ec425f623083c7d24bb52850fe58233236cedf7859af0634b235b9804a9b6285f411d723845d487b86ad2d7d21923ac83cefd21a44746abe23d408d7b7ebb11c9598b23fae9ad46be948d99769242123a5856f3076bb0f92446b421bf8e16c72770d246b988ede5f6fd6ae44e248fce65960711706b7b024b3532a91e5adffa993a24d6246ea024117ab16ba24f83fcedc69700add3762519a2f4d9b9d9094210b253a4b96cb79efb29dfc9255a3777ad9519f2ec0bc257964676bc364d8062972597d04307ec6d9a09eb525b578f4bfa4adb6bd8a325d25c7430c29859e31f225ee78c67d0907362e3d22609cbfe6ce4850853c6e2624543c9139143e53410263e0faf643e20a786b022656fc9369665ba51a46d266f19334c51530d24f61268663e7fec4a3d390d61269cdb18d5aaba922e2d226b27d3ba515253382e7126c748d4db408a50fd6c126db3c779a986c43f566026ee56c5d2b8ef782544e27009670586ced3cd02322711fa36fca6ae1e62c9c272280e8a271b8bbd3b632732296353dc34101ae452740f29455d66e47928fa274edb783b072b71b027f275be31af59371b008a4727680897e7d89aeabbd8827734b19f417868eec95b277da9db8b0fd86c92d6d27872426b98a446c7436f278fb95534d0f98c1e89a279768d066155153184a4279e321174c1fbc8d176227a414a14fb8f2d4ead7527a91018b57c92e1de84927ad24203b434993a636627b0507052f55e675e1fa27b294d150146c1cc7a0227b3f11b6b8c34dda839a27b46536c66c8e3000000
def P1 : ℕ := 0x27b3f11b6b8c34e13d08927b294d150146c204dc9627b0507052f55e6ad5df727ad24203b4349970fc8127a91018b57c92e53a22827a414a14fb8f2d838baf279e321174c1fbcc11d7e279768d0661551564b61d278fb95534d0f98f448dc27872426b98a446f8d5d8277da9db8b0fd86f9f54d27734b19f4178691ec9f527680897e7d89aedafa11275be31af59371b2f05e7274edb783b072b748c0532740f29455d66e4a62c112732296353dc3412df9a3272280e8a271b8be8d1fd2711fa36fca6ae211115d27009670586ced3f737f926ee56c5d2b8ef7abddee26db3c779a986c46836a026c748d4db408a538105e26b27d3ba5152535fc41b269cdb18d5aaba949d72f268663e7fec4a3d5f630d266f19334c51530f808ee2656fc9369665ba76c462263e0faf643e20a9cf3da2624543c913914409283d2609cbfe6ce4850a89e5a25ee78c67d0907385b5db25d25c7430c2985c0766c25b578f4bfa4adb8d91da2597d04307ec6d9c1ceec257964676bc364da10c06255a3777ad9519f4ee594253a4b96cb79efb4982312519a2f4d9b9d90b3432124f83fcedc69700cc775124d6246ea024117c93e6624b3532a91e5ae01846bd248fce65960711723ed08246b988ede5f6fd87a36f2446b421bf8e16c8ec1e5242123a5856f30787896d23fae9ad46be948f4ff5723d408d7b7ebb11e452ca23ac83cefd21a448ef71c23845d487b86ad2f1f35c235b9804a9b62860dc9c0233236cedf7859b09b39323083c7d24bb52869e8b222ddabefffd050edcac0e22b2881242f1006c688762286d3d8d9101259d71c0225a924291f8afc3e87e2222dc657edc0531ad6fc52200732ae78ea3c0947fb21d29bd6bfbef93ed220e21a4437fc55f374dbd54e21756d531f0fbefb474cf21461c8693483c27176cd21165458500521294bd9e20e6180eb1e1acd92896a20b56af80aa26144185fa2084506a6733db3c394642052cbc3552204776d2ca2020e067a78ba343e3e431fee91c33b9653dcaeaf01fbbe348bc67002784ed61f88d87166a2f31bde71b1f5574bccb7dad4254c081f21bbb09357a7a149dc21eedb0d83ff23a08968681eb957c4ee3ce100f59941e84b40d17c026ac85a871e4fc94c53aa78a3923741e1a9b2317833b4b6c0901de52d367788714bfb6dc1daf832fe6bb53a37bdf91d79a0bcf6a03c660f23f1d43898f16b64b782df241d0d415b53ab318710a3d1cd6cbda164f9228a4cb91ca02cc6e2507265331fe1c6967e014ba2cf72fa921c3280e6a249694985c2b1bfb7b9dd58e95a9c8a8c1bc45bcb0ce86841cbedb1b8d25357859ed3b0e94e1b55dba5d740aaede66c91b1e82e635ef672e4bc691ae71ec1ab321aa86178f1aafb30415bfa0cf3937c1a784379d99db420c56b31a40d3ef9d7bc77251abc1a09683208094d992991f19d2040d7d4c01133f85e199aab4ddbfabd53a53bb196361be3ae17b067d899192c2b28a652ffffc0c1318f50b55ddacd297c4b0f18be060d10f1fef8085c318871f139e813b4a5f55718505a2cd0eaf5dc5cd8e1819bb199cebd618ec42017e345985f9036ba8199417acfd649c851cc9659511776e636bc9b2bdb85c89174103c3cc80149e1a8d2170b59bd3bb2f6f59c9a116d5ebd09bb82cf62db5316a0bda75f90ef9e0958a166bd2e69b7b419517d4916372f2ec4fe8740a9ec81602d61b73492e390b23b15cecb431fe3c0a05a0e5159b1236e7bdbaff518621567ae824c987525ca4d61534a3aaf6d4681a266671501f53077a51464ff56114cfa68c0bafc4fdcceed149dbb305e1963ca46913146c36894c078d057d7f8143b1bfba89906fda18b7140a6ee50159bb689497413da329b6336471874b4813aa6a6d1ff32c1aaca00137b19a0942ba946805c9134c4373eddc30f40e0fd131deb1cf37c6f02fd1da12f013c8cbacc4813eb7b12c2c09bc57b1527005321295f4b12142b87df308e1269b31ada2b55e808c25123dfee1704a67d57bce61212db03b36b17541e2cb11e84a768e8015bb4f1af11be5024d3c30e91574671194eeef09853fe11adea116c29ab37b4bb12dd61711440324b619c3f912641111c7e1bfb4fb723c20a310f59d466c7cd3b2bcc5210cf634e2dcc37c999ca910a9d2d1f3ad51792c0d71084ee64d4dbf869a3e301060b88e1d3456cfe55c0103d33c92155ba40a5f7d101a6285131756c59cd990ff84724d6d1f8356fccb0fd6e3fed9818f3709b770fb63b5ce7c1788dac94a0f964f7c05a64e4d5d5370f77228c477803684208b0f58b6b0ab4efaa63d1e80f3b0dfef396ba89885c00f1e2a7f8278cfe661a820f020e2d3632610a156fb0ee6baf54656e337eed010ecc32b722025401ee4480eb277444efd4798b9c840e998a6049d50c9b2528c0e816dc066ea15331974f0e6a230bb476c46cac9480e53abdadd90adae0e4100e3e09b80e26430cb88ea0e293e1ed7faddef3d1530e154a7c18a2fbfc442ab0e02302de08278c8135f10deff0835ace7b036797d0dde8cbcb694ba21d40be0dce060b10c9af84623dd0dbe5d905f5f34301a31a0daf945f5d64f9f8a1abd0da1ab7b78343cce833c60d94a3d8bda7f69029ec30d887e5bcb62cd5575e7d0d7d3bd9bf23e1b1445da0d72dd18282b8fd39d52d0d6962ccf9b123d3bb2c10d60cd9e7e6a6eb41015f0d591e234d2616ed1594f0d5254e23e796c775babc0d4c72526382756b419040d4776dafdbed55e4d2bb0d4362d377f81eac84c580d403683604609d8cc2ab0d3df2226326fc2361fb60d3c95d847af336280b5e0d3c21bcecceda10284620d3c95d847af33627f65a0d3df2226326fc235f5a70d403683604609d8c83870d4362d377f81eac7f8150d4776dafdbed55e4694d0d4c72526382756b39a5d0d5254e23e796c77526cd0d591e234d2616ed0b0070d60cd9e7e6a6eb4042ac0d6962ccf9b123d3ade910d72dd18282b8fd38eb6b0d7d3bd9bf23e1b1346710d887e5bcb62cd55649560d94a3d8bda7f690173c40da1ab7b78343cce6f2d40daf945f5d64f9f88c3bd0dbe5d905f5f3430035ef0dce060b10c9af844a0690dde8cbcb694ba21ba6e00deff0835ace7b034c9130e02302de08278c7f6ed90e154a7c18a2fbfc264c00e293e1ed7faddef1dc700e3e09b80e26430c97ce80e53abdadd90adadec0c50e6a230bb476c46c88e8b0e816dc066ea1532f44f40e998a6049d50c9afe8660eb277444efd479891a640ecc32b722025401c49fc0ee6baf54656e337c3a580f020e2d36326109e8bc10f1e2a7f8278cfe6336820f3b0dfef396ba89588c40f58b6b0ab4efaa60bbb60f77228c477803680f0eb0f964f7c05a64e4d28bed0fb63b5ce7c1788d766180fd6e3fed9818f36d1e1e0ff84724d6d1f8353650a101a6285131756c561b2e103d33c92155ba40692241060b88e1d3456cfa6d331084ee64d4dbf86963a2810a9d2d1f3ad5178ea10b10cf634e2dcc37c9560cf10f59d466c7cd3b27741d111c7e1bfb4fb7237abc411440324b619c3f8c9467116c29ab37b4bb12926ef1194eeef09853fe0ce12011be5024d3c30e91089a711e84a768e8015bafe8a01212db03b36b1753cbb13123dfee1704a67d5276291269b31ada2b55e7b26061295f4b12142b87d9aaad12c2c09bc57b1526a5f2d12f013c8cbacc480e24ef131deb1cf37c6f029ea61134c4373eddc30f3ad82e137b19a0942ba9461db3b13aa6a6d1ff32c1a47d4613da329b633647180dbf3140a6ee50159bb682b714143b1bfba89906fd362da146c36894c078d050fe28149dbb305e1963c9d6ad814cfa68c0bafc4fd5abce1501f53077a514648ace21534a3aaf6d46819af8091567ae824c98752551019159b1236e7bdbafed5cc215cecb431fe3c09fdbddc1602d61b73492e388a74116372f2ec4fe874026b53166bd2e69b7b4194920cb16a0bda75f90ef9d80f7216d5ebd09bb82cf5a2b0f170b59bd3bb2f6f50ee9b174103c3cc80149d8a2711776e636bc9b2bdaf2a3317acfd649c851cc8cfa6917e345985f9036b9e8d781819bb199cebd61850a2d18505a2cd0eaf5dbbe51e18871f139e813b49bddc018be060d10f1fef763e5818f50b55ddacd2971d321192c2b28a652ffff162ef196361be3ae17b05cfd89199aab4ddbfabd52f460719d2040d7d4c01128b7491a09683208094d98723e91a40d3ef9d7bc771970a31a784379d99db420076f11aafb30415bfa0ce77d461ae71ec1ab321aa79ca171b1e82e635ef672d836df1b55dba5d740aaed1a8591b8d25357859ed3a3f11f1bc45bcb0ce86840f8c111bfb7b9dd58e95a8f1c481c3280e6a2496948ab18a1c6967e014ba2cf6512ac1ca02cc6e250726450be81cd6cbda164f9227be7841d0d415b53ab3186264f61d43898f16b64b773f8d41d79a0bcf6a03c651c9e91daf832fe6bb53a28529c1de52d367788714b007771e1a9b2317833b4a6cc191e4fc94c53aa78a28e8de1e84b40d17c026ab7d8bf1eb957c4ee3ce0ffe8f841eedb0d83ff23a07854f51f21bbb09357a7a033fcc1f5574bccb7dad413a26a1f88d87166a2f31abf0ab1fbbe348bc67002660a671fee91c33b9653db8574d2020e067a78ba342b5a342052cbc35522047639d112084506a6733db3b00bbe20b56af80aa26142da91d20e6180eb1e1acd7e570821165458500521280346321461c8693483c25c956021756d531f0fbef9f39d021a4437fc55f374c63f5721d29bd6bfbef93d72fb62200732ae78ea3bf2f7d0222dc657edc053196c050225a924291f8afc2777a52286d3d8d91012585ff3722b2881242f1006aeb21822ddabefffd050ec4704923083c7d24bb5285145f0233236cedf7859af0a835235b9804a9b6285f4542023845d487b86ad2d811ce23ac83cefd21a4474a7ed23d408d7b7ebb11c9943f23fae9ad46be948d9cfaf242123a5856f3076be6e02446b421bf8e16c72aaa2246b988ede5f6fd6b159d248fce65960711706e6c724b3532a91e5adffac62524d6246ea024117ab418724f83fcedc69700adfc322519a2f4d9b9d909447c3253a4b96cb79efb2a048b255a3777ad9519f2ee395257964676bc364d8083932597d04307ec6d9a0bde225b578f4bfa4adb6bf60d25d25c7430c29859e4da625ee78c67d0907362fddf2609cbfe6ce48508554df2624543c9139143e54af3263e0faf643e20a7880642656fc9369665ba51b85b266f19334c51530d261e8268663e7fec4a3d391e8e269cdb18d5aaba922f2b326b27d3ba515253383d1226c748d4db408a50fe42f26db3c779a986c43f62a826ee56c5d2b8ef7825f7e27009670586ced3cd0c572711fa36fca6ae1e635c2272280e8a271b8bbd43972732296353dc34101b5942740f29455d66e4792f71274edb783b072b71b082c275be31af59371b008f3727680897e7d89aeabc1c827734b19f417868eeccf8277da9db8b0fd86c9307427872426b98a446c745ee278fb95534d0f98c1ea9e279768d0661551531863b279e321174c1fbc8d189827a414a14fb8f2d4eae5727a91018b57c92e1de8e427ad24203b434993a63c727b0507052f55e675e22e27b294d150146c1cc7a1727b3f11b6b8c34dda839d27b46536c66c8e3000000
def P2 : ℕ := 0x1a40d3ef9d7bc76dfa2c71a09683208094d94e3e7a19d2040d7d4c010f0b680199aab4ddbfabd4f8262e196361be3ae17b026baf7192c2b28a652fffbbfa0918f50b55ddacd293d405c18be060d10f1fef427e3718871f139e813b468ecd318505a2cd0eaf5d89c0031819bb199cebd6153ad9017e345985f9036b6df61117acfd649c851cc5d24fe1776e636bc9b2bd801397174103c3cc80149aa4781170b59bd3bb2f6f234c4216d5ebd09bb82cf2d3e4516a0bda75f90ef9abd53c166bd2e69b7b4191d963716372f2ec4fe873d78d7c1602d61b73492e35e734e15cecb431fe3c09d430fd159b1236e7bdbafc474341567ae824c987522cc9221534a3aaf6d4681734ffb1501f53077a514621a11914cfa68c0bafc4faf39b1149dbb305e1963c778fd7146c36894c078d02bb7bc143b1bfba89906faeae88140a6ee50159bb65e926a13da329b63364715d448813aa6a6d1ff32c18170ba137b19a0942ba943f5737134c4373eddc30f18da66131deb1cf37c6f008708f12f013c8cbacc47ed2cd712c2c09bc57b15249e69c1295f4b12142b87b9af781269b31ada2b55e5ba60a123dfee1704a67d336f4b1212db03b36b1751e2b4011e84a768e8015b91cdcd11be5024d3c30e8f2e1d11194eeef09853fdefaa4b116c29ab37b4bb10c5f2611440324b619c3f7039bd111c7e1bfb4fb721bbc5310f59d466c7cd3b0bee0610cf634e2dcc37c7a423b10a9d2d1f3ad51773e8281084ee64d4dbf867be52d1060b88e1d3456ce07a5a103d33c92155ba3ecffb0101a6285131756c3ce7670ff84724d6d1f833a8e400fd6e3fed9818f354a2a50fb63b5ce7c1788bf444c0f964f7c05a64e4bac22e0f77228c4778036697da10f58b6b0ab4efaa499d4d0f3b0dfef396ba87ebdae0f1e2a7f8278cfe4cbd370f020e2d36326108862be0ee6baf54656e3366601e0ecc32b7220254006bd120eb277444efd47973d9560e998a6049d50c99af1c70e816dc066ea1531a97590e6a230bb476c46b4288f0e53abdadd90adacaa1080e3e09b80e26430b5a20e0e293e1ed7faddede45220e154a7c18a2fbfaf0fab0e02302de08278c6c5aae0deff0835ace7b021f4890dde8cbcb694ba20910b00dce060b10c9af83247520dbe5d905f5f342ee18b30daf945f5d64f9f76e1220da1ab7b78343ccd549a40d94a3d8bda7f68f002cd0d887e5bcb62cd5450f690d7d3bd9bf23e1b0242640d72dd18282b8fd281c160d6962ccf9b123d2a42d10d60cd9e7e6a6eb2fd9600d591e234d2616ec078120d5254e23e796c7651f140d4c72526382756a3c1cb0d4776dafdbed55d4becd0d4362d377f81eab87a970d403683604609d7d31fe0d3df2226326fc226cf080d3c95d847af33618f99e0d3c21bcecceda0f3b0830d3c95d847af336195f600d3df2226326fc2279a990d403683604609d7e63720d4362d377f81eaba12090d4776dafdbed55d6bc5e0d4c72526382756a625a30d5254e23e796c767e9630d591e234d2616ec3a90d0d60cd9e7e6a6eb3371450d6962ccf9b123d2e41e20d72dd18282b8fd2c829e0d7d3bd9bf23e1b0710b40d887e5bcb62cd54a45d90d94a3d8bda7f68f5a1bb0da1ab7b78343ccdb51770daf945f5d64f9f7d52460dbe5d905f5f342f4f39c0dce060b10c9af8398c7a0dde8cbcb694ba210c09a0deff0835ace7b02a0fbc0e02302de08278c74e1bb0e154a7c18a2fbfb803280e293e1ed7faddee7a5ae0e3e09b80e26430bf704e0e53abdadd90adad4dda90e6a230bb476c46bed4440e816dc066ea15325b2de0e998a6049d50c9a67ddd0eb277444efd4797fd6c80ecc32b72202540132cb10ee6baf54656e337342c30f020e2d363261095b94a0f1e2a7f8278cfe5a88930f3b0dfef396ba88cfec90f58b6b0ab4efaa58551f0f77228c477803678ad280f964f7c05a64e4ca6a720fb63b5ce7c1788cf665a0fd6e3fed9818f3653f970ff84724d6d1f834ba734101a6285131756c4e7d85103d33c92155ba3ff14271060b88e1d3456cf30e621084ee64d4dbf868efa0710a9d2d1f3ad517877f1d10cf634e2dcc37c8e5c9c10f59d466c7cd3b208d2d111c7e1bfb4fb7230e1a311440324b619c3f85e6a1116c29ab37b4bb12295131194eeef09853fe066abe11be5024d3c30e90a2e5111e84a768e8015ba9a7eb1212db03b36b175369494123dfee1704a67d4c69771269b31ada2b55e7532bb1295f4b12142b87d3d06312c2c09bc57b152649d8112f013c8cbacc48087b80131deb1cf37c6f02458ce134c4373eddc30f355e18137b19a0942ba945c784513aa6a6d1ff32c19f311513da329b63364717ba62d140a6ee50159bb67d9760143b1bfba89906fce58e1146c36894c078d04c0996149dbb305e1963c988b5914cfa68c0bafc4fd0e10e1501f53077a514643f68f1534a3aaf6d46819655d31567ae824c987525081b1159b1236e7bdbafe8e1db15cecb431fe3c09f9562a1602d61b73492e384527a16372f2ec4fe873fe292c166bd2e69b7b41944f0fd16a0bda75f90ef9d3f1b616d5ebd09bb82cf561f1f170b59bd3bb2f6f4cf433174103c3cc80149d4b94e1776e636bc9b2bdab521117acfd649c851cc89330617e345985f9036b9ad6951819bb199cebd6181638a18505a2cd0eaf5db84e7d18871f139e813b49856e418be060d10f1fef72c70618f50b55ddacd296e6b1d192c2b28a652fffee0a00196361be3ae17b059b377199aab4ddbfabd52c0a9919d2040d7d4c011258a481a09683208094d98405201a40d3ef9d7bc77165fdc1a784379d99db41fd73f81aafb30415bfa0ce487e91ae71ec1ab321aa76e2231b1e82e635ef672d55c221b55dba5d740aaecedaa11b8d25357859ed3a1303c1bc45bcb0ce86840cd7d41bfb7b9dd58e95a8c74811c3280e6a24969488160b1c6967e014ba2cf6283461ca02cc6e25072642886e1cd6cbda164f922796fc91d0d415b53ab3185ff8cd1d43898f16b64b77198121d79a0bcf6a03c64f74631daf832fe6bb53a2608281de52d367788714adc7e91e1a9b2317833b4a497481e4fc94c53aa78a26bea01e84b40d17c026ab5b8ed1eb957c4ee3ce0ffc79f51eedb0d83ff23a07649811f21bbb09357a7a013e4c1f5574bccb7dad411aab81f88d87166a2f31aa02a11fbbe348bc670026425df1fee91c33b9653db67c222020e067a78ba342988402052cbc3552204761d4302084506a6733db3ae4bcb20b56af80aa26142bf1f420e6180eb1e1acd7ca8872116545850052127e8e6721461c8693483c25af7c621756d531f0fbef9da47621a4437fc55f374c4b21b21d29bd6bfbef93d5aa762200732ae78ea3bf17a6b222dc657edc0531954aa6225a924291f8afc2609942286d3d8d9101258498a122b2881242f1006ad52db22ddabefffd050ec3184723083c7d24bb5284ff509233236cedf7859aef5e4a235b9804a9b6285f3111323845d487b86ad2d6d58123ac83cefd21a4473724223d408d7b7ebb11c8651923fae9ad46be948d8a6f0242123a5856f3076ac46b2446b421bf8e16c718e5a246b988ede5f6fd69ff66248fce65960711705d68424b3532a91e5adff9bbbb24d6246ea024117aa3cda24f83fcedc69700acfd262519a2f4d9b9d90934e3c253a4b96cb79efb29106e255a3777ad9519f2df4c7257964676bc364d7f99fa2597d04307ec6d99fd96325b578f4bfa4adb6b168e25d25c7430c29859d730e25ee78c67d090736228132609cbfe6ce48508483c72624543c9139143e47e74263e0faf643e20a77b8652656fc9369665ba50f4c4266f19334c51530d1a29f268663e7fec4a3d38637b269cdb18d5aaba9223bbe26b27d3ba515253378a2326c748d4db408a50f352e26db3c779a986c43eb77d26ee56c5d2b8ef781b81127009670586ced3cc68902711fa36fca6ae1e5958a272280e8a271b8bbca6d82732296353dc341011c372740f29455d66e478995f274edb783b072b71a754e275be31af59371affff7727680897e7d89aeab350f27734b19f417868ee4331277da9db8b0fd86c8a98827872426b98a446c6c1c8278fb95534d0f98c16927279768d0661551531075d279e321174c1fbc8c9c3f27a414a14fb8f2d4e346d27a91018b57c92e1d715427ad24203b4349939ee7c27b0507052f55e6756f1327b294d150146c1cc091727b3f11b6b8c34dda14a327b46536c66c8e2ff92f727b3f11b6b8c34dda187a27b294d150146c1cc10cc27b0507052f55e6757aae27ad24203b4349939fe0327a91018b57c92e1d84d027a414a14fb8f2d4e4be6279e321174c1fbc8cb7bc279768d066155153126e7278fb95534d0f98c18cc527872426b98a446c6e984277da9db8b0fd86c8d56c27734b19f417868ee734527680897e7d89aeab695d275be31af59371b003809274edb783b072b71ab22e2740f29455d66e478da972732296353dc3410161d2272280e8a271b8bbcf0e12711fa36fca6ae1e5e40c27009670586ced3ccbb9626ee56c5d2b8ef7820fa726db3c779a986c43f13af26c748d4db408a50f960826b27d3ba51525337efb2269cdb18d5aaba922a60f268663e7fec4a3d38d29b266f19334c51530d2169c2656fc9369665ba516dab263e0faf643e20a7836452624543c9139143e5015a2609cbfe6ce4850850bc225ee78c67d0907362b53225d25c7430c29859e055f25b578f4bfa4adb6bae212597d04307ec6d9a07647257964676bc364d803c3f255a3777ad9519f2e9c7e253a4b96cb79efb29bda72519a2f4d9b9d9094010924f83fcedc69700adb59724d6246ea024117aafb0024b3532a91e5adffa7fa9248fce65960711706a04c246b988ede5f6fd6acf1a2446b421bf8e16c72640d242123a5856f3076ba03023fae9ad46be948d988db23d408d7b7ebb11c94d3c23ac83cefd21a447460b223845d487b86ad2d7ca53235b9804a9b6285f40c5c233236cedf7859af0601e23083c7d24bb52850fd7d22ddabefffd050ec4277222b2881242f1006ae68d32286d3d8d91012585b57c225a924291f8afc272d69222dc657edc053196758c2200732ae78ea3bf2ac7a21d29bd6bfbef93d6e3c721a4437fc55f374c5f2c621756d531f0fbef9eec9421461c8693483c25c47702116545850052127fe5b820e6180eb1e1acd7e079920b56af80aa26142d58e12084506a6733db3afbaad2052cbc35522047634b232020e067a78ba342b07601fee91c33b9653db8038a1fbbe348bc6700265b5ad1f88d87166a2f31ab9af31f5574bccb7dad4134baa1f21bbb09357a7a02e7fd1eedb0d83ff23a077fc101eb957c4ee3ce0ffe35811e84b40d17c026ab77d951e4fc94c53aa78a288c841e1a9b2317833b4a66e891de52d367788714afa8a81daf832fe6bb53a27f2871d79a0bcf6a03c65168851d43898f16b64b77396191d0d415b53ab3186200dd1cd6cbda164f9227b82041ca02cc6e25072644a4f91c6967e014ba2cf64aa461c3280e6a2496948a47a51bfb7b9dd58e95a8eb0dd1bc45bcb0ce86840f1f181b8d25357859ed3a382901b55dba5d740aaed1382d1b1e82e635ef672d7c50f1ae71ec1ab321aa79569a1aafb30415bfa0ce708131a784379d99db42000000
def P3 : ℕ := 0x1a40d3ef9d7bc77524a511a09683208094d9bf0ffa19d2040d7d4c0115fb972199aab4ddbfabd56561f0196361be3ae17b09236c9192c2b28a65300025bd0f18f50b55ddacd29a5519b18be060d10f1fefa8e49718871f139e813b4cdaf2118505a2cd0eaf5dece4f01819bb199cebd61b53bb217e345985f9036bcdf3e317acfd649c851ccbb98e11776e636bc9b2bddd03d1174103c3cc8014a05ba41170b59bd3bb2f6f7d479c16d5ebd09bb82cf85c83416a0bda75f90efa02f3a3166bd2e69b7b419734ee116372f2ec4fe8742be61d1602d61b73492e3b1718315cecb431fe3c0a25da4d159b1236e7bdbb014ce0d1567ae824c987527bd8df1534a3aaf6d4681c11adf1501f53077a51466e2c5314cfa68c0bafc4ffa8a59149dbb305e1963cc1aaf2146c36894c078d074a23a143b1bfba89906ff66d46140a6ee50159bb6a52a3013da329b6336471a2ba0c13aa6a6d1ff32c1c5c89e137b19a0942ba9482960b134c4373eddc30f5b04a6131deb1cf37c6f0498aa712f013c8cbacc482d3b1f12c2c09bc57b15288ed5b1295f4b12142b87f7b2e41269b31ada2b55e98aa48123dfee1704a67d6f786f1212db03b36b175593d4e11e84a768e8015bcbecb911be5024d3c30e92c117d1194eeef09853fe27ee8c116c29ab37b4bb143bbc011440324b619c3fa6b265111c7e1bfb4fb725154af10f59d466c7cd3b40a9ae10cf634e2dcc37cae24b810a9d2d1f3ad517a6f4f51084ee64d4dbf86ae1fb61060b88e1d3456d11e5ff103d33c92155ba41d9fc1101a6285131756c6cbf290ff84724d6d1f8369a0e80fd6e3fed9818f382f35e0fb63b5ce7c1788ecd6320f964f7c05a64e4e798530f77228c4778036959b080f58b6b0ab4efaa7504ef0f3b0dfef396ba8a972770f1e2a7f8278cfe76c2070f020e2d3632610b1ba6a0ee6baf54656e338f0d6f0ecc32b722025402ec2c80eb277444efd4799b3a230e998a6049d50c9c1b0530e816dc066ea15340b6430e6a230bb476c46d9aa690e53abdadd90adaef885b0e3e09b80e26430d9f1580e293e1ed7faddf01fed90e154a7c18a2fbfd236390e02302de08278c8ef0740deff0835ace7b043fbdf0dde8cbcb694ba22a8be50dce060b10c9af85338aa0dbe5d905f5f3430e826c0daf945f5d64f9f96c56e0da1ab7b78343ccf4aaad0d94a3d8bda7f690ee2b50d887e5bcb62cd56370490d7d3bd9bf23e1b20264d0d72dd18282b8fd4585100d6962ccf9b123d4732dc0d60cd9e7e6a6eb4c52750d591e234d2616edc7c200d5254e23e796c780b0060d4c72526382756bee1810d4776dafdbed55ef6f210d4362d377f81ead2bd5b0d403683604609d9708fd0d3df2226326fc2403c060d3c95d847af33631fe570d3c21bcecceda10c4ead0d3c95d847af33631989f0d3df2226326fc23f70880d403683604609d95d7a60d4362d377f81ead1260f0d4776dafdbed55ed71bf0d4c72526382756bc7de00d5254e23e796c77de5f70d591e234d2616ed94b6e0d60cd9e7e6a6eb48bae30d6962ccf9b123d4334260d72dd18282b8fd411eec0d7d3bd9bf23e1b1b586a0d887e5bcb62cd55e3a4f0d94a3d8bda7f690944440da1ab7b78343cceea3600daf945f5d64f9f9054d80dbe5d905f5f34307a8190dce060b10c9af84bf4200dde8cbcb694ba222dca20deff0835ace7b03be15a0e02302de08278c866a1e0e154a7c18a2fbfc9437a0e293e1ed7faddef89f130e3e09b80e26430d023e60e53abdadd90adae54c8f0e6a230bb476c46ceff900e816dc066ea153359ba20e998a6049d50c9b625280eb277444efd4798f3da40ecc32b722025402254230ee6baf54656e33822bcc0f020e2d3632610a464e80f1e2a7f8278cfe68f7be0f3b0dfef396ba89b32770f58b6b0ab4efaa664e410f77228c4778036866cab0f964f7c05a64e4d7f1400fb63b5ce7c1788dcb55a0fd6e3fed9818f37257a90ff84724d6d1f83588938101a6285131756c5b2a55103d33c92155ba40b8c9b1060b88e1d3456cff534e1084ee64d4dbf869b0c3b10a9d2d1f3ad517935f6610cf634e2dcc37c9a0bc310f59d466c7cd3b2c0bf9111c7e1bfb4fb723c30d711440324b619c3f9106fd116c29ab37b4bb12d87541194eeef09853fe112f9e11be5024d3c30e914c68711e84a768e8015bb4142a1212db03b36b17540d58e123dfee1704a67d567fda1269b31ada2b55e7f1f321295f4b12142b87dd939712c2c09bc57b1526e381812f013c8cbacc4811ee1c131deb1cf37c6f02da411134c4373eddc30f3e82a0137b19a0942ba946576ac13aa6a6d1ff32c1a809f413da329b6336471845a1b140a6ee50159bb68626f0143b1bfba89906fd6c4a5146c36894c078d054521c149dbb305e1963ca0b12e14cfa68c0bafc4fd8e4bd1501f53077a51464bd8a01534a3aaf6d46819e16cc1567ae824c98752582216159b1236e7bdbaff0622e15cecb431fe3c0a00b6ea1602d61b73492e38b942316372f2ec4fe874054c3a166bd2e69b7b4194bf5e916a0bda75f90ef9dad8f816d5ebd09bb82cf5ce92b170b59bd3bb2f6f53a17c174103c3cc80149db4a461776e636bc9b2bdb1c72817acfd649c851cc8f8caa17e345985f9036ba115311819bb199cebd6187878818505a2cd0eaf5dbe584518871f139e813b49e46dd18be060d10f1fef789d9418f50b55ddacd297428a4192c2b28a652ffff3aee2196361be3ae17b05f4012199aab4ddbfabd5317f4d19d2040d7d4c0112ae7711a09683208094d9894b191a40d3ef9d7bc771b8efe1a784379d99db42028c9b1aafb30415bfa0ce98a631ae71ec1ab321aa7bcecb1b1e82e635ef672da334b1b55dba5d740aaed39c9f1b8d25357859ed3a5dd601bc45bcb0ce868411706e1bfb7b9dd58e95a90f8e11c3280e6a2496948c867e1c6967e014ba2cf66e01b1ca02cc6e25072646d1f11cd6cbda164f9227da6441d0d415b53ab318641c8b1d43898f16b64b775a95b1d79a0bcf6a03c653737f1daf832fe6bb53a29f55e1de52d367788714b1a37f1e1a9b2317833b4a861831e4fc94c53aa78a2a77c41e84b40d17c026ab9613d1eb957c4ee3ce100011b31eedb0d83ff23a079d0ef1f21bbb09357a7a04b5aa1f5574bccb7dad41512461f88d87166a2f31ad5a9d1fbbe348bc67002676e861fee91c33b9653db9b5b12020e067a78ba342cb2f42052cbc3552204764f0442084506a6733db3b1597a20b56af80aa26142ef17820e6180eb1e1acd7f9a1821165458500521281723e21461c8693483c25dce1a21756d531f0fbefa06d7f21a4437fc55f374c76e0f21d29bd6bfbef93d8598a2200732ae78ea3bf41cd4222dc657edc053197e098225a924291f8afc2893442286d3d8d91012587164122b2881242f1006afc49e22ddabefffd050ec57e5e23083c7d24bb528524fa5233236cedf7859af1ad9c235b9804a9b6285f5554a23845d487b86ad2d90ecc23ac83cefd21a4475a0cf23d408d7b7ebb11ca891723fae9ad46be948dac08e242123a5856f3076cd3d52446b421bf8e16c7393bd246b988ede5f6fd6bfaed248fce65960711707c85a24b3532a91e5adffba40b24d6246ea024117ac1bcf24f83fcedc69700aed2eb2519a2f4d9b9d90951afa253a4b96cb79efb2ad44e255a3777ad9519f2faff2257964676bc364d814c972597d04307ec6d9a1839a25b578f4bfa4adb6cb88725d25c7430c29859f0cf025ee78c67d0907363ba042609cbfe6ce4850860ded2624543c9139143e600f4263e0faf643e20a7933652656fc9369665ba526868266f19334c51530d30f0c268663e7fec4a3d39c8d5269cdb18d5aaba9239a2826b27d3ba51525338e1c126c748d4db408a510862326db3c779a986c44001ec26ee56c5d2b8ef782fc1b27009670586ced3cda6572711fa36fca6ae1e6cd30272280e8a271b8bbdd87d2732296353dc3410247fc2740f29455d66e479bf65274edb783b072b71b95b5275be31af59371b011a5f27680897e7d89aeac4a9827734b19f417868ef5379277da9db8b0fd86c9b4af27872426b98a446c7c7eb278fb95534d0f98c26a65279768d066155153203d5279e321174c1fbc8d940d27a414a14fb8f2d4f27af27a91018b57c92e1e602727ad24203b434993ad8fd27b0507052f55e676555f27b294d150146c1cceb4b27b3f11b6b8c34ddaf2da27b46536c66c8e3006d4d27b3f11b6b8c34ddaeefe27b294d150146c1cce38c27b0507052f55e67649b827ad24203b434993ac96527a91018b57c92e1e4c9627a414a14fb8f2d4f101d279e321174c1fbc8d7872279768d0661551531e429278fb95534d0f98c246a127872426b98a446c7a005277da9db8b0fd86c9889e27734b19f417868ef233427680897e7d89aeac1615275be31af59371b00e195274edb783b072b71b589a2740f29455d66e4797dee2732296353dc34102021f272280e8a271b8bbd8e2e2711fa36fca6ae1e67e6427009670586ced3cd530226ee56c5d2b8ef782a43226db3c779a986c43fa56426c748d4db408a51024ef26b27d3ba515253387bd4269cdb18d5aaba9232f76268663e7fec4a3d395951266f19334c51530d29aa92656fc9369665ba51ef17263e0faf643e20a78b5192624543c9139143e57d9f2609cbfe6ce485085858025ee78c67d09073632c7125d25c7430c29859e7a2825b578f4bfa4adb6c207b2597d04307ec6d9a0e63a257964676bc364d80a9d2255a3777ad9519f2f07b8253a4b96cb79efb2a268f2519a2f4d9b9d909467a624f83fcedc69700ae19f024d6246ea024117ab5d1c24b3532a91e5adffadf8e248fce65960711706fe01246b988ede5f6fd6b2aa52446b421bf8e16c72bd74242123a5856f3076bf77823fae9ad46be948d9de0a23d408d7b7ebb11c9a05923ac83cefd21a4474b1c223845d487b86ad2d8195c235b9804a9b6285f45961233236cedf7859af0ab2623083c7d24bb52851468d22ddabefffd050ec46e8e22b2881242f1006aeae002286d3d8d91012585f8bf225a924291f8afc276ec7222dc657edc053196b5092200732ae78ea3bf2ea1b21d29bd6bfbef93d71f8e21a4437fc55f374c62cb821756d531f0fbef9f24b421461c8693483c25c7dc2211654585005212801a3f20e6180eb1e1acd7e3a5920b56af80aa26142d89de2084506a6733db3afe9ea2052cbc355220476378a32020e067a78ba342b33261fee91c33b9653db82d9a1fbbe348bc6700265de081f88d87166a2f31abc19c1f5574bccb7dad41370a51f21bbb09357a7a030b4b1eedb0d83ff23a0781db31eb957c4ee3ce0ffe557b1e84b40d17c026ab79be91e4fc94c53aa78a28a9341e1a9b2317833b4a689971de52d367788714afc2161daf832fe6bb53a280a561d79a0bcf6a03c6517eb61d43898f16b64b773aaae1d0d415b53ab3186213d71cd6cbda164f9227b93651ca02cc6e25072644b4c21c6967e014ba2cf64b8781c3280e6a2496948a54411bfb7b9dd58e95a8ebbe41bc45bcb0ce86840f288b1b8d25357859ed3a38a6f1b55dba5d740aaed13e781b1e82e635ef672d7c9c61ae71ec1ab321aa7959be1aafb30415bfa0ce709a41a784379d99db42000000

def unpack (P h : ℕ) : ℤ := (((P >>> (84*h)) % 19342813113834066795298816 : ℕ):ℤ)-2*Q

def W (h : ℕ) : IB×IB := (⟨unpack P0 h,unpack P1 h⟩,⟨unpack P2 h,unpack P3 h⟩)

def checkAt (h : ℕ) : Bool :=
  (h==383 || decide (W (h+1) = rotateStep baseC192 baseS192 (W h))) &&
    (List.range 5).all (fun i => decide (NumericCheck Sphere4D7Table.F W false h i) &&
      decide (NumericCheck Sphere4D7Table.F W true h i))

def shard (b : ℕ) : Bool := (List.range 8).all fun j => checkAt (8*b+j)

theorem W0 : W 0 = rotateInit := by decide +kernel

theorem all_from_shards (ok : ∀ b : Fin 48, shard (b : ℕ)=true) :
    ∀ h<384, checkAt h=true := by
  intro h hh
  let b : Fin 48 := ⟨h/8,by omega⟩
  have hv := List.all_eq_true.mp (ok b) (h%8) (List.mem_range.mpr (by omega))
  have he : 8*(b:ℕ)+h%8=h := by dsimp [b]; omega
  simpa only [he] using hv

end Sphere4D7RotationData
end

-- Sphere4D7RotationChecked
section
namespace Sphere4D7RotationChecked

open Sphere4D7RotationData Sphere4D7PowerTable Sphere4Rotate Sphere4AlgebraicCell

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def h0 : shard 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h1 : shard 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h2 : shard 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h3 : shard 3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def h4 : shard 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h5 : shard 5 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h6 : shard 6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h7 : shard 7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def h8 : shard 8 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h9 : shard 9 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h10 : shard 10 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h11 : shard 11 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def h12 : shard 12 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h13 : shard 13 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h14 : shard 14 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h15 : shard 15 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def h16 : shard 16 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h17 : shard 17 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h18 : shard 18 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h19 : shard 19 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def h20 : shard 20 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h21 : shard 21 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h22 : shard 22 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h23 : shard 23 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def h24 : shard 24 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h25 : shard 25 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h26 : shard 26 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h27 : shard 27 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def h28 : shard 28 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h29 : shard 29 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h30 : shard 30 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h31 : shard 31 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def h32 : shard 32 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h33 : shard 33 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h34 : shard 34 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h35 : shard 35 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def h36 : shard 36 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h37 : shard 37 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h38 : shard 38 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h39 : shard 39 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def h40 : shard 40 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h41 : shard 41 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h42 : shard 42 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h43 : shard 43 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def h44 : shard 44 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h45 : shard 45 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h46 : shard 46 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem h47 : shard 47 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checks : ∀ h<384, checkAt h=true := all_from_shards (by
  intro b
  fin_cases b
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact h34
  · exact h35
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact h43
  · exact h44
  · exact h45
  · exact h46
  · exact h47)

end Sphere4D7RotationChecked
end

-- Sphere4D7PowerBounds
section
namespace Sphere4D7PowerTable
open Sphere4Rotate Sphere4AlgebraicCell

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

theorem magnitude_ok {a : IB} {c : ℝ} (ha : a.valid c) (hc : c≤1)
    (hr : rootOK (radix a)) (s : Bool) :
    (magnitude s a).valid |realGram3 s c| := by
  have hR := sub_ok (translate_ok 10 1 (by decide)) (mul_ok (translate_ok 36 7 (by decide)) ha)
  have hroot := root_ok hR hr
  have H : 1 ≤ Real.sqrt (10-(36/7:ℝ)*c) := by
    have hz : 1 ≤ 10-(36/7:ℝ)*c := by linarith only [hc]
    simpa using Real.sqrt_le_sqrt hz
  cases s
  · have h := mul_ok (translate_ok 1 3 (by decide)) (add_ok hroot (translate_ok (-1) 1 (by decide)))
    simp only [Int.cast_ofNat,Int.cast_one,div_one,Int.cast_neg] at h
    have hz : 0≤(Real.sqrt (10-(36/7:ℝ)*c)-1)/3 :=
      div_nonneg (sub_nonneg.mpr H) (by norm_num)
    rw [show realGram3 false c=(Real.sqrt (10-(36/7:ℝ)*c)-1)/3 by
      simp [realGram3,sign]]
    rw [abs_of_nonneg hz]
    rw [show (Real.sqrt (10-(36/7:ℝ)*c)-1)/3 =
      (1/3:ℝ)*(Real.sqrt (10-(36/7:ℝ)*c)+ -1) by ring]
    exact h
  · have h := mul_ok (translate_ok 1 3 (by decide)) (add_ok hroot (translate_ok 1 1 (by decide)))
    simp only [Int.cast_ofNat,Int.cast_one,div_one] at h
    have hz : (-(Real.sqrt (10-(36/7:ℝ)*c))-1)/3≤0 := by
      have hp := Real.sqrt_nonneg (10-(36/7:ℝ)*c)
      linarith
    rw [show realGram3 true c=(-(Real.sqrt (10-(36/7:ℝ)*c))-1)/3 by simp [realGram3,sign]]
    rw [abs_of_nonpos hz]
    rw [show -((-(Real.sqrt (10-(36/7:ℝ)*c))-1)/3) =
      (1/3:ℝ)*(Real.sqrt (10-(36/7:ℝ)*c)+1) by ring]
    exact h

end Sphere4D7PowerTable
end

-- Sphere4D7PowerTable
section
open scoped BigOperators
namespace Sphere4D7PowerTable
open Sphere4Rotate Sphere4AlgebraicCell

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

theorem table_error_of_check (F : Bool → ℕ → ℕ → ℕ) (W : ℕ → IB×IB) (s : Bool) (h i : ℕ)
    (w : (W h).1.valid (Real.cos (h*δ192))) (hv : NumericCheck F W s h i) :
    |(((F s h i : ℕ):ℝ)/(valueQ:ℝ)) - |realGram3 s (Real.cos (h*δ192))|^i| ≤ 200/(valueQ:ℝ)
    ∧ F s h i ≤ 8*valueQ ∧ (i=0 → F s h i=valueQ) := by
  let B := pw (magnitude s (W h).1) i
  obtain ⟨hRoot,hl,hu,hF,hZ⟩ := hv
  have vb : B.valid (|realGram3 s (Real.cos (h*δ192))|^i) :=
    power_ok (magnitude_ok w (Real.cos_le_one _) hRoot s) i
  let p : ℝ := 1000000000000
  let q : ℝ := valueQ
  let f : ℝ := F s h i
  have hl' : f*p - 200*p ≤ (B.l:ℝ) := by
    have h := (Int.cast_le (R := ℝ)).2 hl
    simpa only [p,f,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using h
  have hu' : (B.u:ℝ) ≤ f*p + 200*p := by
    have h := (Int.cast_le (R := ℝ)).2 hu
    simpa only [p,f,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using h
  have hpp : 0< p := by norm_num [p]
  have hqq : 0< q := by norm_num [q,valueQ]
  have hQ : (Q:ℝ)=p*q := by norm_num [Q,p,q,valueQ]
  have ha : p*(f-200)≤(B.l:ℝ) := by
    rw [mul_sub,mul_comm p f,mul_comm p (200:ℝ)]; exact hl'
  have hb : (B.u:ℝ)≤ p*(f+200) := by
    rw [mul_add,mul_comm p f,mul_comm p (200:ℝ)]; exact hu'
  have hlv := vb.1
  have huv := vb.2
  rw [hQ] at hlv huv
  exact ⟨error_from_scaled_bounds p q f 200 _ _ _ hpp hqq ha hb hlv huv,hF,hZ⟩

theorem gram_sign (s : Bool) (c : ℝ) (hc : c≤1) :
    realGram3 s c=(if s then -1 else (1:ℝ))*|realGram3 s c| := by
  have H : 1 ≤ Real.sqrt (10-(36/7:ℝ)*c) := by
    have hz : 1 ≤ 10-(36/7:ℝ)*c := by linarith only [hc]
    simpa using Real.sqrt_le_sqrt hz
  cases s
  · have hp : 0 ≤ realGram3 false c := by
      unfold realGram3 sign
      norm_num
      linarith only [H]
    simp [abs_of_nonneg hp]
  · have hp : realGram3 true c ≤ 0 := by
      unfold realGram3 sign
      norm_num
      linarith only [H]
    simp [abs_of_nonpos hp]

theorem signed_of_absolute_error (F : ℕ) (s : Bool) (i : ℕ) (c : ℝ) (hc : c≤1)
    (h : |(F : ℝ)/(valueQ : ℝ) - |realGram3 s c|^i| ≤ 200/(valueQ:ℝ)) :
    |((if s then -1 else (1:ℝ))^i)*(F:ℝ) - (valueQ:ℝ)*(realGram3 s c)^i| ≤ 200 := by
  let η : ℝ := if s then -1 else 1
  let V := |realGram3 s c|^i
  have hQ : (0:ℝ)<(valueQ:ℝ) := by norm_num [valueQ]
  have hη : |η|=1 := by cases s <;> norm_num [η]
  have hV : |(F:ℝ) - (valueQ:ℝ)*V| ≤ 200 := by
    have he : (F:ℝ)-(valueQ:ℝ)*V=((F:ℝ)/(valueQ:ℝ)-V)*(valueQ:ℝ) := by
      field_simp
    rw [he,abs_mul,abs_of_pos hQ]
    exact (le_div_iff₀ hQ).mp h
  have hz : (realGram3 s c)^i=η^i*V := by
    calc
      _ = (η*|realGram3 s c|)^i := congrArg (fun x : ℝ => x^i) (gram_sign s c hc)
      _ = _ := by rw [mul_pow]
  change |η^i*(F:ℝ)-(valueQ:ℝ)*(realGram3 s c)^i| ≤ 200
  rw [hz,show η^i*(F:ℝ)-(valueQ:ℝ)*(η^i*V)=η^i*((F:ℝ)-(valueQ:ℝ)*V) by ring,
    abs_mul,abs_pow,hη,one_pow,one_mul]
  exact hV

end Sphere4D7PowerTable
end

-- Sphere4D7RotationData
section
namespace Sphere4D7RotationData
open Sphere4Rotate Sphere4D7PowerTable Sphere4AlgebraicCell

theorem rotationWitness (ok : ∀ h<384, checkAt h=true) :
    ∀ h<384, (W h).1.valid (Real.cos (h*δ192)) ∧ (W h).2.valid (Real.sin (h*δ192)) := by
  intro h hh
  refine rotateGrid192_compatible W 383 W0 ?_ h (by omega)
  intro j hj
  have hp := (Bool.and_eq_true_iff.mp (ok j (by omega))).1
  have hj' : j≠383 := by omega
  simp only [checkAt,beq_eq_false_iff_ne.mpr hj',Bool.false_or,decide_eq_true_eq] at hp
  exact hp

theorem error (ok : ∀ h<384, checkAt h=true) (s : Bool) (h i : ℕ) (hh : h<384) (hi : i≤4) :
    |(Sphere4D7Table.F s h i : ℝ)/(valueQ : ℝ) - |realGram3 s (Real.cos (h*δ192))|^i| ≤ 200/(valueQ:ℝ)
      ∧ Sphere4D7Table.F s h i ≤ 8*valueQ ∧ (i=0 → Sphere4D7Table.F s h i=valueQ) := by
  have hw := rotationWitness ok h hh
  have hv := (Bool.and_eq_true_iff.mp (ok h hh)).2
  have v := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hv i (List.mem_range.mpr (by omega)))
  have hp : NumericCheck Sphere4D7Table.F W s h i := by
    cases s
    · exact of_decide_eq_true v.1
    · exact of_decide_eq_true v.2
  exact table_error_of_check Sphere4D7Table.F W s h i hw.1 hp

end Sphere4D7RotationData
end

-- Sphere4D7Deriv
section
open scoped BigOperators
namespace Sphere4D7Deriv

noncomputable def rad (x : ℝ) : ℝ := 10-(36/7:ℝ)*Real.cos x
noncomputable def g (s x : ℝ) : ℝ := (s*Real.sqrt (rad x)-1)/9
noncomputable def g₁ (s x : ℝ) : ℝ := s*(36/7:ℝ)*Real.sin x/(18*Real.sqrt (rad x))
noncomputable def g₂ (s x : ℝ) : ℝ :=
  s*(36/7:ℝ)*Real.cos x/(18*Real.sqrt (rad x)) -
    s*(36/7:ℝ)^2*(Real.sin x)^2/(36*(Real.sqrt (rad x))^3)

lemma rad_lower (x : ℝ) : 34/7 ≤ rad x := by unfold rad; linarith [Real.cos_le_one x]
lemma rad_upper (x : ℝ) : rad x ≤ 106/7 := by unfold rad; linarith [Real.neg_one_le_cos x]
lemma rad_pos (x : ℝ) : 0 < rad x := by linarith [rad_lower x]
lemma sq_rad_root (x : ℝ) : (Real.sqrt (rad x))^2=rad x := Real.sq_sqrt (rad_pos x).le
lemma root_bound (x : ℝ) : 11/5 ≤ Real.sqrt (rad x) ∧ Real.sqrt (rad x) ≤ 39/10 := by
  have hr := sq_rad_root x
  have h0 : 0 ≤ Real.sqrt (rad x) := Real.sqrt_nonneg _
  constructor
  · apply (sq_le_sq₀ (by norm_num) h0).mp
    linarith only [hr,rad_lower x]
  · apply (sq_le_sq₀ h0 (by norm_num)).mp
    linarith only [hr,rad_upper x]

lemma rad_deriv (x : ℝ) : HasDerivAt rad ((36/7:ℝ)*Real.sin x) x := by
  unfold rad
  simpa only [mul_neg,neg_neg] using
    (((Real.hasDerivAt_cos x).const_mul (36/7)).const_sub 10)

lemma root_deriv (x : ℝ) :
    HasDerivAt (fun y => Real.sqrt (rad y)) ((36/7:ℝ)*Real.sin x/(2*Real.sqrt (rad x))) x := by
  have h := (Real.hasDerivAt_sqrt (rad_pos x).ne').comp x (rad_deriv x)
  simpa only [Function.comp_def,div_eq_mul_inv,one_mul,mul_comm] using h

lemma g_deriv (s x : ℝ) : HasDerivAt (g s) (g₁ s x) x := by
  have h := (((root_deriv x).const_mul s).sub_const 1).div_const 9
  change HasDerivAt (g s) _ x at h
  have he : s*((36/7:ℝ)*Real.sin x/(2*Real.sqrt (rad x)))/9=g₁ s x := by
    unfold g₁
    ring
  rwa [he] at h

lemma g₁_deriv (s x : ℝ) : HasDerivAt (g₁ s) (g₂ s x) x := by
  have hp : 0< Real.sqrt (rad x) := Real.sqrt_pos.2 (rad_pos x)
  have hn : (18:ℝ)*Real.sqrt (rad x) ≠ 0 := mul_ne_zero (by norm_num) hp.ne'
  have h := ((Real.hasDerivAt_sin x).const_mul (s*(36/7))).div ((root_deriv x).const_mul 18) hn
  change HasDerivAt (g₁ s) _ x at h
  have he : ((s*(36/7)*Real.cos x*(18*Real.sqrt (rad x)) -
      s*(36/7)*Real.sin x*(18*((36/7)*Real.sin x/(2*Real.sqrt (rad x)))))/
      (18*Real.sqrt (rad x))^2) = g₂ s x := by
    unfold g₂
    have hz := hp.ne'
    field_simp
    ring
  rwa [he] at h

lemma abs_g (s x : ℝ) (hs : |s|=1) : |g s x| ≤ 11/20 := by
  unfold g
  rw [abs_div,abs_of_nonneg (show (0:ℝ)≤9 by norm_num)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<9)).2
  have ht := abs_sub (s*Real.sqrt (rad x)) 1
  rw [abs_mul,hs,one_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_one] at ht
  linarith only [ht,(root_bound x).2]

lemma abs_g₁ (s x : ℝ) (hs : |s|=1) : |g₁ s x| ≤ 1/10 := by
  have hp : 0 < Real.sqrt (rad x) := Real.sqrt_pos.2 (rad_pos x)
  unfold g₁
  rw [abs_div,abs_mul,abs_mul,hs,one_mul,abs_of_nonneg (show (0:ℝ)≤36/7 by norm_num),
    abs_of_nonneg (by positivity : 0≤18*Real.sqrt (rad x))]
  apply (div_le_iff₀ (by positivity : 0<18*Real.sqrt (rad x))).2
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,sq_abs,sq_rad_root]
  unfold rad
  have hc := Real.sin_sq_add_cos_sq x
  have hh := sq_nonneg ((36/7:ℝ)*Real.cos x - (81/50:ℝ))
  nlinarith only [hc,hh]

lemma abs_g₂ (s x : ℝ) (hs : |s|=1) : |g₂ s x| ≤ 13/100 := by
  let Q := Real.sqrt (rad x)
  have hp : 0 < Q := Real.sqrt_pos.2 (rad_pos x)
  let A := (36/7:ℝ)*Real.cos x/(18*Q)
  let B := (36/7:ℝ)^2*(Real.sin x)^2/(36*Q^3)
  have hE : g₂ s x=s*(A-B) := by unfold g₂; dsimp [A,B,Q]; ring
  rw [hE,abs_mul,hs,one_mul]
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hs2 : (Real.sin x)^2 ≤ 1 := by
    have h := Real.sin_sq_add_cos_sq x
    nlinarith only [h,sq_nonneg (Real.cos x)]
  have hA (z : ℝ) (hZ : 0< z) (hQ : z≤ Q) :
      |A| ≤ (36/7:ℝ)/(18*z) := by
    rw [show |A|=(36/7:ℝ)*|Real.cos x|/(18*Q) by
      unfold A; rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤36/7),
       abs_of_nonneg (by positivity : (0:ℝ)≤18*Q)]]
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · have hc := Real.abs_cos_le_one x
      linarith only [hc]
    · linarith
  have hB (z : ℝ) (hZ : 0< z) (hQ : z≤ Q) :
      B ≤ (36/7:ℝ)^2/(36*z^3) := by
    unfold B
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · nlinarith only [hs2]
    · have hh := pow_le_pow_left₀ hZ.le hQ 3
      linarith
  by_cases hc : 0 ≤ Real.cos x
  · have ha : 0 ≤ A := by dsimp [A]; positivity
    have hu := hA (11/5) (by norm_num) (root_bound x).1
    rw [abs_of_nonneg ha] at hu
    have hv := hB (11/5) (by norm_num) (root_bound x).1
    apply abs_le.mpr
    constructor <;> linarith only [hu,hv,ha,hB0]
  · have hq : 3 ≤ Q := by
      apply (sq_le_sq₀ (by norm_num) hp.le).mp
      unfold Q
      rw [sq_rad_root]
      unfold rad
      linarith only [le_of_not_ge hc]
    have hu := hA 3 (by norm_num) hq
    have hv := hB 3 (by norm_num) hq
    have he := abs_sub A B
    rw [abs_of_nonneg hB0] at he
    linarith only [he,hu,hv]

end Sphere4D7Deriv
end

-- Sphere4D7GridScore
section
namespace Sphere4D7GridScore
open Sphere4D7RotationChecked Sphere4D7PowerTable Sphere4Rotate Sphere4D7Error
open Sphere4AlgebraicCell Sphere4D7Dual

open Sphere4D7RotationData

theorem unsigned_error (s : Bool) (h i : ℕ) (hh : h<384) (hi : i≤4) :
    |(Sphere4D7Table.F s h i : ℝ)/(valueQ : ℝ) - |realGram3 s (Real.cos (h*δ192))|^i| ≤ 200/(valueQ:ℝ)
      ∧ Sphere4D7Table.F s h i ≤ 8*valueQ ∧ (i=0 → Sphere4D7Table.F s h i=valueQ) :=
  error checks s h i hh hi

theorem signed_error (s : Bool) (h i : ℕ) (hh : h<384) (hi : i≤4) :
    |((if s then -1 else (1:ℝ))^i)*(Sphere4D7Table.F s h i:ℝ) -
      (valueQ:ℝ)*(realGram3 s (Real.cos (h*δ192)))^i| ≤ 200 :=
  signed_of_absolute_error _ s i _ (Real.cos_le_one _) (unsigned_error s h i hh hi).1

def signedF (s : Bool) (h i : ℕ) : ℤ :=
  (if s then -1 else (1:ℤ))^i*(Sphere4D7Table.F s h i : ℤ)

theorem signed_same (s : Bool) (h i : ℕ) (hi : i≤4) :
    signedF s h i=Sphere4D7Core.signed s h i := by
  have hc : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl <;> cases s <;> rfl

noncomputable def gridValue (s : Bool) (h : ℕ) : ℝ := realGram3 s (Real.cos (h*δ192))

theorem close (s : Bool) (h : ℕ) (hh : h<384) : Close (signedF s h) (gridValue s h) := by
  intro i hi
  have hE := signed_error s h i hh hi
  cases s <;> simpa [signedF,gridValue,Sphere4D7Error.Q,valueQ] using hE

theorem bounded (s : Bool) (h : ℕ) (hh : h<384) : Bounded (signedF s h) := by
  intro i hi
  have hE := (unsigned_error s h i hh hi).2.1
  have hI : (Sphere4D7Table.F s h i : ℤ) ≤ 8*Sphere4D7Error.Q := by
    norm_num [valueQ] at hE
    norm_num [Sphere4D7Error.Q]
    exact_mod_cast hE
  cases s <;> simpa [signedF,abs_mul,abs_pow] using hI

theorem value_abs (s : Bool) (h : ℕ) : |gridValue s h|≤33/20 := by
  let a : ℝ := if s then -1 else 1
  have ha : |a|=1 := by cases s <;> norm_num [a]
  have ht := Sphere4D7Deriv.abs_g a (h*δ192) ha
  have hE : gridValue s h=3*Sphere4D7Deriv.g a (h*δ192) := by
    unfold gridValue realGram3 Sphere4D7Deriv.g Sphere4D7Deriv.rad
    cases s <;> simp [sign,a] <;> ring
  rw [hE,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
  linarith only [ht]

theorem grid_score_sound (w : D7Weight) (a b σ : Bool) (u v t : ℕ)
    (hu : u<384) (hv : v<384) (ht : t<384) (ε K : ℤ)
    (h : 0< score w (signedF a u) (signedF b v) (signedF σ t) a b σ ε K) :
    margin w < testReal w (gridValue a u) (gridValue b v) (gridValue σ t) a b σ ε K :=
  score_sound w _ _ _ _ _ _ a b σ ε K (bounded b v hv) (close a u hu) (close b v hv) (close σ t ht)
    (value_abs a u) h

end Sphere4D7GridScore
end

-- Sphere4D7FastBasic
section
namespace Sphere4D7Core
open Sphere4Packed Sphere4D7Table

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
theorem peval_eq (w : W) (Z : ℕ → ℤ) (a b σ : Bool) (ε K : ℤ) (A B : ℕ → ℕ) :
    peval w Z a b σ ε K A B = evalNat false A B (poly w Z a b σ ε K) := by
  simp only [peval,poly,evalNat,Bool.false_eq_true,↓reduceIte,add_assoc,add_zero]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
theorem neval_eq (w : W) (Z : ℕ → ℤ) (a b σ : Bool) (ε K : ℤ) (A B : ℕ → ℕ) :
    neval w Z a b σ ε K A B = evalNat true A B (poly w Z a b σ ε K) := by
  simp only [neval,poly,evalNat,↓reduceIte,add_assoc,add_zero]

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
theorem diag_fast : diag = diagMask 144 16 := by decide +kernel
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
theorem pad_fast : pad = bias 144 16 := by decide +kernel

def covers (d h : ℕ) (s : Bool) : Bool :=
  (List.range 5).all fun r =>
    powers s h d r == pack d 16 (fun i => ext s ((h+i)%384) r)

def coversAll (d : ℕ) (s : Bool) :=
  (List.range 384).all (fun h => covers d h s)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
theorem powers_agree (d h : ℕ) (s : Bool) (hcov : covers d h s=true) (r : ℕ)
    (hd : d=145 ∨ d=2320) :
    powers s h d r = pack d 16 (fun i => ext s ((h+i)%384) r) := by
  by_cases hr : r ≤ 4
  · exact eq_of_beq (List.all_eq_true.mp hcov r (List.mem_range.mpr (by omega)))
  · have hne : r ≠ 0 := by omega
    simp only [powers,ext,if_neg hne,if_neg hr]
    rcases hd with rfl|rfl <;> decide +kernel

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
theorem chunk_eval (a b σ : Bool) (ma mb j n : ℕ) (w : W) (ε K : ℤ)
    (hcovA : covers 2320 ((16*n+j)%384) a=true)
    (hcovB : covers 145 (16*n) b=true) (hn : n<24) :
    chunk a b ma mb j n
      (peval w (signed σ j) a b σ ε K) (neval w (signed σ j) a b σ ε K) = true →
    evalCheck 144 16
      (pack 2320 16 (fun i => binary ma ((16*n+i+j)%384)))
      (pack 145 16 (fun i => binary mb (16*n+i)))
      (fun r => pack 2320 16 (fun i => ext a ((16*n+i+j)%384) r))
      (fun r => pack 145 16 (fun i => ext b (16*n+i) r))
      (poly w (signed σ j) a b σ ε K) = true := by
  have hA : (fun r => powers a ((16*n+j)%384) 2320 r) =
      (fun r => pack 2320 16 (fun i => ext a ((16*n+i+j)%384) r)) := by
    funext r
    rw [powers_agree _ _ _ hcovA r (Or.inr rfl)]
    apply pack_congr
    intro i hi
    rw [show ((16*n+j)%384+i)%384=(16*n+i+j)%384 by omega]
  have hB : (fun r => powers b (16*n) 145 r) =
      (fun r => pack 145 16 (fun i => ext b (16*n+i) r)) := by
    funext r
    rw [powers_agree _ _ _ hcovB r (Or.inl rfl)]
    apply pack_congr
    intro i hi
    rw [Nat.mod_eq_of_lt (show 16*n+i < 384 by omega)]
  intro hc
  simp only [chunk,add_zero, hA,hB,peval_eq,neval_eq,diag_fast,pad_fast] at hc
  unfold evalCheck diagCert
  apply Bool.or_eq_true_iff.mp at hc
  rcases hc with hempty|h
  · dsimp only
    rw [eq_of_beq hempty,Nat.zero_and]
    rfl
  · exact h
end Sphere4D7Core
end

-- Sphere4D7Aligned
section
namespace Sphere4D7Core

def alignRow (h : ℕ) : Bool :=
  covers 2320 h false && covers 2320 h true &&
  covers 145 h false && covers 145 h true &&
  (List.range 5).all fun i =>
      decide (Sphere4D7Table.F false h i ≤ 8000000000000 ∧
              Sphere4D7Table.F true h i ≤ 8000000000000)

def alignChunk (n : ℕ) : Bool :=
  (List.range 16).all fun i => alignRow (n*16+i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def packed0 : alignChunk 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed1 : alignChunk 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed2 : alignChunk 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed3 : alignChunk 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def packed4 : alignChunk 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed5 : alignChunk 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed6 : alignChunk 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed7 : alignChunk 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def packed8 : alignChunk 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed9 : alignChunk 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed10 : alignChunk 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed11 : alignChunk 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def packed12 : alignChunk 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed13 : alignChunk 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed14 : alignChunk 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed15 : alignChunk 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def packed16 : alignChunk 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed17 : alignChunk 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed18 : alignChunk 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed19 : alignChunk 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def packed20 : alignChunk 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed21 : alignChunk 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed22 : alignChunk 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem packed23 : alignChunk 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem align_good (h : ℕ) (hh : h < 384) : alignRow h=true := by
  have T : ∀ n < 24, alignChunk n=true := by
    intro n hn
    have casesN : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 ∨ n=23 := by omega
    rcases casesN with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed0
    · exact packed1
    · exact packed2
    · exact packed3
    · exact packed4
    · exact packed5
    · exact packed6
    · exact packed7
    · exact packed8
    · exact packed9
    · exact packed10
    · exact packed11
    · exact packed12
    · exact packed13
    · exact packed14
    · exact packed15
    · exact packed16
    · exact packed17
    · exact packed18
    · exact packed19
    · exact packed20
    · exact packed21
    · exact packed22
    · exact packed23
  have f := List.all_eq_true.mp (T (h/16) (by omega)) (h%16) (List.mem_range.mpr (by omega))
  simpa only [show h/16*16+h%16=h by omega] using f

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem align_left (h : ℕ) (hh : h < 384) (s : Bool) : covers 2320 h s=true := by
  have H := align_good h hh
  simp only [alignRow, Bool.and_eq_true] at H
  cases s
  · exact H.1.1.1.1
  · exact H.1.1.1.2
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem align_right (h : ℕ) (hh : h < 384) (s : Bool) : covers 145 h s=true := by
  have H := align_good h hh
  simp only [alignRow, Bool.and_eq_true] at H
  cases s
  · exact H.1.1.2
  · exact H.1.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
theorem align_bound (s : Bool) (h : ℕ) (hh : h < 384) (i : ℕ) (hi : i≤4) :
    Sphere4D7Table.F s h i ≤ 8000000000000 := by
  have H := align_good h hh
  simp only [alignRow, Bool.and_eq_true] at H
  have U := of_decide_eq_true (List.all_eq_true.mp H.2 i (List.mem_range.mpr (by omega)))
  cases s
  · exact U.1
  · exact U.2

end Sphere4D7Core
end

-- Sphere4D7FastSound
section
namespace Sphere4D7Core
open Sphere4Packed

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 32000 in
private theorem run_score (a b σ : Bool) (ma mb j : ℕ) (w : W) (ε K : ℤ)
    (h l : ℕ) (hl : l<384) (he : h=(l+j)%384)
    (ha : binary ma h=1) (hb : binary mb l=1)
    (hc : run a b σ ma mb j w ε K=true) :
    0 < Sphere4D7Error.score (finW w) (signed a h) (signed b l) (signed σ j) a b σ ε K := by
  let n := l/16
  let i := l%16
  have hn : n < 24 := by unfold n; omega
  have hi : i < 16 := by unfold i; omega
  have hli : 16*n+i=l := by unfold n i; omega
  unfold run at hc
  cases Bool.and_eq_true_iff.mp hc with
  | intro hB hC =>
    have r := List.all_eq_true.mp hC n (List.mem_range.mpr hn)
    have hC' := chunk_eval a b σ ma mb j n w ε K
      (align_left _ (Nat.mod_lt _ (by decide)) _)
      (align_right _ (by omega) _) hn r
    have hx : ∀ q < 16, ∀ r, ext a ((16*n+q+j)%384) r ≤ lim r :=
      fun q _ => ext_le_lim a _ (align_bound a _ (Nat.mod_lt _ (by decide)))
    have hy : ∀ q < 16, ∀ r, ext b (16*n+q) r ≤ lim r :=
      fun q hq => ext_le_lim b _ (align_bound b _ (by omega))
    have hpos := lane_sound (t:=144) (k:=16)
      (u:=fun q => binary ma ((16*n+q+j)%384)) (v:=fun q => binary mb (16*n+q))
      (x:=fun q => ext a ((16*n+q+j)%384)) (y:=fun q => ext b (16*n+q))
      (X:=lim) (Y:=lim) (p:=poly w (signed σ j) a b σ ε K)
      (fun _ _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
      (fun _ _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
      hx hy hB hC' i hi (by simpa only [hli, ← he] using ha) (by simpa only [hli] using hb)
    rw [hli,←he,eval_score] at hpos
    omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 32000 in
theorem cell_scores (ma mb : ℕ) (σ : Bool) (k : ℕ) (cut : ℤ) (wp wm : W)
    (a b : Bool) (h l j : ℕ) (hc : cellOK ma mb σ k cut wp wm=true)
    (hl : l<384) (hj : j=k ∨ j=k+1) (he : h=(l+j)%384)
    (ha : binary (if a then mb else ma) h=1)
    (hb : binary (if b then mb else ma) l=1) :
    0 < Sphere4D7Error.score (finW wp) (signed a h) (signed b l) (signed σ j) a b σ 1000000000 cut ∧
    0 < Sphere4D7Error.score (finW wm) (signed a h) (signed b l) (signed σ j) a b σ (-1000000000) (cut+1) := by
  unfold cellOK at hc
  have hp : pairOK σ ma mb j wp wm cut=true := by
    rcases hj with rfl|rfl
    · exact (Bool.and_eq_true_iff.mp hc).1
    · exact (Bool.and_eq_true_iff.mp hc).2
  have hv : both a b σ (if a then mb else ma) (if b then mb else ma) j wp wm cut = true := by
    simp only [pairOK,Bool.and_eq_true] at hp
    cases a <;> cases b
    · exact hp.1.1.1
    · exact hp.1.1.2
    · exact hp.1.2
    · exact hp.2
  unfold both at hv
  exact ⟨run_score a b σ _ _ j _ _ _ h l hl he ha hb (Bool.and_eq_true_iff.mp hv).1,
    run_score a b σ _ _ j _ _ _ h l hl he ha hb (Bool.and_eq_true_iff.mp hv).2⟩
end Sphere4D7Core
end

-- Sphere4D7Diff
section
namespace Sphere4D7Diff

open Sphere4D7Deriv

noncomputable def fP (s : ℝ) (i : ℕ) (x : ℝ) : ℝ := (g s x)^i
noncomputable def fP₁ (s : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  (i:ℝ)*(g s x)^(i-1)*g₁ s x
noncomputable def fP₂ (s : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  (i:ℝ)*(g s x)^(i-1)*g₂ s x +
    (i:ℝ)*((i-1:ℕ):ℝ)*(g s x)^(i-2)*(g₁ s x)^2

theorem fP_deriv (s : ℝ) (i : ℕ) (x : ℝ) :
    HasDerivAt (fP s i) (fP₁ s i x) x := by
  exact (g_deriv s x).pow i

theorem fP₁_deriv (s : ℝ) (i : ℕ) (x : ℝ) :
    HasDerivAt (fP₁ s i) (fP₂ s i x) x := by
  have h := ((((g_deriv s x).pow (i-1)).const_mul (i:ℝ)).mul (g₁_deriv s x))
  change HasDerivAt (fP₁ s i) _ x at h
  suffices he : fP₂ s i x =
      (i:ℝ)*(((i-1:ℕ):ℝ)*g s x^(i-1-1)*g₁ s x)*g₁ s x +
      (i:ℝ)*g s x^(i-1)*g₂ s x by rw [he]; exact h
  unfold fP₂
  rw [show i-1-1=i-2 by omega]
  ring

noncomputable def radi (i : ℕ) : ℝ :=
  (i:ℝ)*(13/100)*(11/20)^(i-1) +
    (i:ℝ)*((i-1:ℕ):ℝ)*(1/100)*(11/20)^(i-2)

theorem abs_fP (s : ℝ) (hs : |s|=1) (i : ℕ) (x : ℝ) :
    |fP s i x| ≤ (11/20:ℝ)^i := by
  rw [fP,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_g s x hs) _

theorem abs_fP₁ (s : ℝ) (hs : |s|=1) (i : ℕ) (x : ℝ) :
    |fP₁ s i x| ≤ (i:ℝ)*(11/20)^(i-1)/10 := by
  unfold fP₁
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg i), abs_pow]
  rw [div_eq_mul_inv]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_g s x hs) (i-1)
  have h₂ := abs_g₁ s x hs
  rw [show (10:ℝ)⁻¹=1/10 by norm_num]
  gcongr

theorem abs_fP₂ (s : ℝ) (hs : |s|=1) (i : ℕ) (x : ℝ) :
    |fP₂ s i x| ≤ radi i := by
  unfold fP₂ radi
  apply (abs_add_le _ _).trans
  simp only [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) i),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (i-1))]
  rw [show ((i:ℝ)*(13/100)*(11/20)^(i-1) +
        (i:ℝ)*((i-1:ℕ):ℝ)*(1/100)*(11/20)^(i-2)) =
      (i:ℝ)*(11/20)^(i-1)*(13/100) +
        (i:ℝ)*((i-1:ℕ):ℝ)*(11/20)^(i-2)*(1/100) by ring]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_g s x hs) (i-1)
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (abs_g s x hs) (i-2)
  have h₃ : |g₁ s x|^2 ≤ 1/100 := by
    simpa only [show (1/10:ℝ)^2=1/100 by norm_num] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_g₁ s x hs) 2
  have h₄ := abs_g₂ s x hs
  gcongr

noncomputable def budget (i j : ℕ) : ℝ :=
  radi i*(11/20)^j + radi j*(11/20)^i +
    2*(i:ℝ)*(j:ℝ)*(1/100)*(11/20)^(i+j-2)

noncomputable def seg (a b t : ℝ) : ℝ := a + b*t

theorem seg_deriv (a b t : ℝ) : HasDerivAt (seg a b) b t := by
  have h := ((hasDerivAt_id t).const_mul b).const_add a
  rw [mul_one] at h
  exact h

noncomputable def mon (s u : ℝ) (i j : ℕ) (a b c d t : ℝ) : ℝ :=
  fP s i (seg a b t) * fP u j (seg c d t)
noncomputable def mon₁ (s u : ℝ) (i j : ℕ) (a b c d t : ℝ) : ℝ :=
  b*fP₁ s i (seg a b t)*fP u j (seg c d t) +
  d*fP s i (seg a b t)*fP₁ u j (seg c d t)
noncomputable def mon₂ (s u : ℝ) (i j : ℕ) (a b c d t : ℝ) : ℝ :=
  b^2*fP₂ s i (seg a b t)*fP u j (seg c d t) +
  d^2*fP s i (seg a b t)*fP₂ u j (seg c d t) +
  2*b*d*fP₁ s i (seg a b t)*fP₁ u j (seg c d t)

theorem mon_deriv (s u : ℝ) (i j : ℕ) (a b c d t : ℝ) :
    HasDerivAt (mon s u i j a b c d) (mon₁ s u i j a b c d t) t := by
  have h := ((fP_deriv s i (seg a b t)).comp t (seg_deriv a b t)).mul
    ((fP_deriv u j (seg c d t)).comp t (seg_deriv c d t))
  change HasDerivAt (mon s u i j a b c d) _ t at h
  suffices he : mon₁ s u i j a b c d t =
      fP₁ s i (seg a b t)*b*fP u j (seg c d t) +
      fP s i (seg a b t)*(fP₁ u j (seg c d t)*d) by rw [he]; exact h
  unfold mon₁
  ring

theorem mon₁_deriv (s u : ℝ) (i j : ℕ) (a b c d t : ℝ) :
    HasDerivAt (mon₁ s u i j a b c d) (mon₂ s u i j a b c d t) t := by
  have h₁ := (fP₁_deriv s i (seg a b t)).comp t (seg_deriv a b t)
  have h₂ := (fP_deriv u j (seg c d t)).comp t (seg_deriv c d t)
  have h₃ := (fP_deriv s i (seg a b t)).comp t (seg_deriv a b t)
  have h₄ := (fP₁_deriv u j (seg c d t)).comp t (seg_deriv c d t)
  have h := ((h₁.const_mul b).mul h₂).add ((h₃.const_mul d).mul h₄)
  change HasDerivAt (mon₁ s u i j a b c d) _ t at h
  suffices he : mon₂ s u i j a b c d t =
      (b*(fP₂ s i (seg a b t)*b)*fP u j (seg c d t) +
        b*fP₁ s i (seg a b t)*(fP₁ u j (seg c d t)*d)) +
      (d*(fP₁ s i (seg a b t)*b)*fP₁ u j (seg c d t) +
        d*fP s i (seg a b t)*(fP₂ u j (seg c d t)*d)) by rw [he]; exact h
  unfold mon₂
  ring

theorem cross_budget (i j : ℕ) :
    ((i:ℝ)*(11/20)^(i-1)/10) * ((j:ℝ)*(11/20)^(j-1)/10) =
      (i:ℝ)*(j:ℝ)*(1/100)*(11/20)^(i+j-2) := by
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
  (i:ℝ)*(j:ℝ)*(1/100)*(11/20)^(i+j-2)
noncomputable def leftC (i j : ℕ) : ℝ := radi i*(11/20)^j + crossC i j
noncomputable def rightC (i j : ℕ) : ℝ := radi j*(11/20)^i + crossC i j

theorem abs_mon₂_aniso (s u : ℝ) (hs : |s|=1) (hu : |u|=1) (i j : ℕ)
    (a b c d t : ℝ) :
    |mon₂ s u i j a b c d t| ≤ b^2*leftC i j + d^2*rightC i j := by
  let x := seg a b t
  let y := seg c d t
  change |b^2*fP₂ s i x*fP u j y + d^2*fP s i x*fP₂ u j y +
    2*b*d*fP₁ s i x*fP₁ u j y| ≤ _
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  simp only [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ)≤2), sq_abs]
  have hbd : 2*|b| *|d| ≤ b^2+d^2 := by
    nlinarith only [sq_nonneg (|b| -|d|),sq_abs b,sq_abs d]
  calc
    _ ≤ b^2*radi i*(11/20)^j + d^2*(11/20)^i*radi j +
        (b^2+d^2)*(((i:ℝ)*(11/20)^(i-1)/10)*((j:ℝ)*(11/20)^(j-1)/10)) := by
      have hx := abs_fP s hs i x
      have hy := abs_fP u hu j y
      have hx₁ := abs_fP₁ s hs i x
      have hy₁ := abs_fP₁ u hu j y
      have hx₂ := abs_fP₂ s hs i x
      have hy₂ := abs_fP₂ u hu j y
      calc
        _ ≤ b^2*radi i*(11/20)^j + d^2*(11/20)^i*radi j +
            (b^2+d^2)*((i:ℝ)*(11/20)^(i-1)/10)*((j:ℝ)*(11/20)^(j-1)/10) := by
              gcongr <;> (unfold radi <;> positivity)
        _ = _ := by ring
    _ = _ := by unfold leftC rightC crossC; rw [cross_budget]; ring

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

theorem mon_remainder (s u : ℝ) (hs : |s|=1) (hu : |u|=1) (i j : ℕ)
    (a b c d : ℝ) :
    |mon s u i j a b c d 1 - mon s u i j a b c d 0 -
      mon₁ s u i j a b c d 0| ≤ (b^2*leftC i j+d^2*rightC i j)/2 :=
  taylor01 (mon_deriv s u i j a b c d) (mon₁_deriv s u i j a b c d)
    (abs_mon₂_aniso s u hs hu i j a b c d)

abbrev Pair (i j : ℕ) : Prop :=
  (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨ (i=0 ∧ j=4) ∨
  (i=1 ∧ j=1) ∨ (i=1 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=2 ∧ j=2)

noncomputable def m₀ : ℕ → ℕ → ℝ
  | 0,0 => 37
  | 0,2 | 2,0 => 37/7
  | 0,4 | 4,0 => 37/21
  | 2,2 => 37/63
  | _,_ => 0
noncomputable def m₁ : ℕ → ℕ → ℝ
  | 1,1 => 37/7
  | 1,3 | 3,1 => 37/21
  | _,_ => 0
noncomputable def m₂ : ℕ → ℕ → ℝ
  | 2,2 => 74/63
  | _,_ => 0

theorem moment_split (z : ℝ) (i j : ℕ) (h : Pair i j) :
    Sphere4Angles.moment 37 7 z i j = m₀ i j + m₁ i j*z + m₂ i j*z^2 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [Sphere4Angles.moment,m₀,m₁,m₂] <;> ring

noncomputable def target (s : ℝ) (i j : ℕ) (x : ℝ) : ℝ :=
  (m₀ i j + m₁ i j*fP s 1 x + m₂ i j*fP s 2 x-fP s i x-fP s j x)/35
noncomputable def target₁ (s : ℝ) (i j : ℕ) (x : ℝ) : ℝ :=
  (m₁ i j*fP₁ s 1 x+m₂ i j*fP₁ s 2 x-fP₁ s i x-fP₁ s j x)/35
noncomputable def target₂ (s : ℝ) (i j : ℕ) (x : ℝ) : ℝ :=
  (m₁ i j*fP₂ s 1 x+m₂ i j*fP₂ s 2 x-fP₂ s i x-fP₂ s j x)/35

theorem target_deriv (s : ℝ) (i j : ℕ) (x : ℝ) :
    HasDerivAt (target s i j) (target₁ s i j x) x := by
  have h := ((((((fP_deriv s 1 x).const_mul (m₁ i j)).const_add (m₀ i j)).add
    ((fP_deriv s 2 x).const_mul (m₂ i j))).sub (fP_deriv s i x)).sub (fP_deriv s j x)).div_const 35
  exact h

theorem target₁_deriv (s : ℝ) (i j : ℕ) (x : ℝ) :
    HasDerivAt (target₁ s i j) (target₂ s i j x) x := by
  have h := (((((fP₁_deriv s 1 x).const_mul (m₁ i j)).add
    ((fP₁_deriv s 2 x).const_mul (m₂ i j))).sub (fP₁_deriv s i x)).sub (fP₁_deriv s j x)).div_const 35
  exact h

theorem abs_target₂ (s : ℝ) (hs : |s|=1) (i j : ℕ) (h : Pair i j) (x : ℝ) :
    |target₂ s i j x| ≤ 3/50 := by
  unfold target₂
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤35)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<35)).2
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  apply (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans
  simp only [abs_mul]
  calc
    _ ≤ |m₁ i j| *radi 1+|m₂ i j| *radi 2+radi i+radi j := by
      have h₁ := abs_fP₂ s hs 1 x
      have h₂ := abs_fP₂ s hs 2 x
      have hi := abs_fP₂ s hs i x
      have hj := abs_fP₂ s hs j x
      gcongr
    _ ≤ _ := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        norm_num [m₁,m₂,radi]

theorem target_remainder (s : ℝ) (hs : |s|=1) (i j : ℕ) (h : Pair i j) (a b : ℝ) :
    |target s i j (seg a b 1)-target s i j (seg a b 0)-b*target₁ s i j (seg a b 0)| ≤
      (b^2*(3/50))/2 := by
  apply taylor01 (f:=fun t => target s i j (seg a b t))
    (D:=fun t => b*target₁ s i j (seg a b t))
    (E:=fun t => b^2*target₂ s i j (seg a b t))
  · intro t
    have ht := (target_deriv s i j (seg a b t)).comp t (seg_deriv a b t)
    rw [mul_comm] at ht
    exact ht
  · intro t
    have ht := ((target₁_deriv s i j (seg a b t)).comp t (seg_deriv a b t)).const_mul b
    change HasDerivAt (fun q => b*target₁ s i j (seg a b q)) _ t at ht
    suffices he : b^2*target₂ s i j (seg a b t)=b*(target₂ s i j (seg a b t)*b) by
      simpa only [he] using ht
    ring
  · intro t
    rw [abs_mul,abs_of_nonneg (sq_nonneg b)]
    exact mul_le_mul_of_nonneg_left (abs_target₂ s hs i j h _) (sq_nonneg b)

noncomputable def feat (s u v : ℝ) (i j : ℕ) (a b c d e f t : ℝ) : ℝ :=
  (3:ℝ)^(i+j)*((mon s u i j a b c d t+mon s u j i a b c d t)/2-
    target v i j (seg e f t))
noncomputable def featD (s u v : ℝ) (i j : ℕ) (a b c d e f t : ℝ) : ℝ :=
  (3:ℝ)^(i+j)*((mon₁ s u i j a b c d t+mon₁ s u j i a b c d t)/2-
    f*target₁ v i j (seg e f t))

theorem featD_linear (s u v : ℝ) (i j : ℕ) (a b c d e f : ℝ) :
    featD s u v i j a b c d e f 0 =
      b*((3:ℝ)^(i+j)*(fP₁ s i a*fP u j c+fP₁ s j a*fP u i c)/2)+
      d*((3:ℝ)^(i+j)*(fP s i a*fP₁ u j c+fP s j a*fP₁ u i c)/2)-
      f*((3:ℝ)^(i+j)*target₁ v i j e) := by
  simp only [featD,mon₁,seg,mul_zero,add_zero]
  ring

theorem feat_remainder (s u v : ℝ) (hs : |s|=1) (hu : |u|=1) (hv : |v|=1)
    (i j : ℕ) (h : Pair i j) (a b c d e f : ℝ) :
    |feat s u v i j a b c d e f 1-feat s u v i j a b c d e f 0-
      featD s u v i j a b c d e f 0| ≤
    (3:ℝ)^(i+j)*((b^2+d^2)*budget i j/2+f^2*(3/50))/2 := by
  let L := mon s u i j a b c d 1-mon s u i j a b c d 0-mon₁ s u i j a b c d 0
  let R := mon s u j i a b c d 1-mon s u j i a b c d 0-mon₁ s u j i a b c d 0
  let T := target v i j (seg e f 1)-target v i j (seg e f 0)-f*target₁ v i j (seg e f 0)
  have hEq : feat s u v i j a b c d e f 1-feat s u v i j a b c d e f 0-
      featD s u v i j a b c d e f 0 = (3:ℝ)^(i+j)*((L+R)/2-T) := by
    dsimp [feat,featD,L,R,T]; ring
  rw [hEq,abs_mul,abs_of_nonneg (by positivity : 0≤(3:ℝ)^(i+j))]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hL : |L|≤(b^2*leftC i j+d^2*rightC i j)/2 := mon_remainder s u hs hu i j a b c d
  have hR : |R|≤(b^2*leftC j i+d^2*rightC j i)/2 := mon_remainder s u hs hu j i a b c d
  have hT : |T|≤(f^2*(3/50))/2 := target_remainder v hv i j h e f
  have hLR : |(L+R)/2-T| ≤ (|L| +|R|)/2+|T| := by
    apply (abs_sub _ _).trans
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact add_le_add (div_le_div_of_nonneg_right (abs_add_le L R) (by norm_num : (0:ℝ)≤2)) le_rfl
  have hc : crossC j i = crossC i j := by unfold crossC; rw [Nat.add_comm j i]; ring
  have eLR : (b^2*leftC i j+d^2*rightC i j)/2/2+
      (b^2*leftC j i+d^2*rightC j i)/2/2=(b^2+d^2)*budget i j/4 := by
    unfold leftC rightC; rw [hc]; unfold crossC budget; ring
  linarith only [hL,hR,hT,hLR,eLR]

end Sphere4D7Diff
end

-- Sphere4D7Interp
section
open scoped BigOperators
namespace Sphere4D7Interp

open Sphere4D7Error Sphere4D7Dual Sphere4D7Diff Sphere4AlgebraicCell

def sg (s : Bool) : ℝ := if s then -1 else 1

theorem abs_sg (s : Bool) : |sg s| = 1 := by cases s <;> norm_num [sg]

noncomputable def gram (s : Bool) (x : ℝ) : ℝ := realGram3 s (Real.cos x)

theorem gram_eq (s : Bool) (x : ℝ) : gram s x = 3*Sphere4D7Deriv.g (sg s) x := by
  unfold gram realGram3 Sphere4D7Deriv.g Sphere4D7Deriv.rad
  cases s <;> simp [sign,sg] <;> ring

theorem feat_eq (s u v : Bool) (i j : ℕ) (h : Pair i j) (a b c d e f t : ℝ) :
    feat (sg s) (sg u) (sg v) i j a b c d e f t =
      realFeature (gram s (seg a b t)) (gram u (seg c d t)) (gram v (seg e f t)) i j := by
  simp only [feat,mon, Sphere4D7Diff.target, fP,realFeature,gram_eq]
  rw [show (3*Sphere4D7Deriv.g (sg v) (seg e f t))/3 = Sphere4D7Deriv.g (sg v) (seg e f t) by ring]
  rw [moment_split _ i j h]
  simp only [mul_pow,pow_add,pow_one]
  ring

theorem budget_nonneg (i j : ℕ) : 0 ≤ Sphere4D7Diff.budget i j := by unfold Sphere4D7Diff.budget radi; positivity

private theorem cap (j : Fin 8) :
    (31/(25*192^2):ℝ)*3^((Pairs j).1+(Pairs j).2)*(Sphere4D7Diff.budget (Pairs j).1 (Pairs j).2+3/50) ≤
    ((L j : ℝ)-10000)/(Q : ℝ) := by
  fin_cases j <;> norm_num [Pairs,L,Q,Sphere4D7Diff.budget,radi]

noncomputable def width : ℝ := Real.pi/192

variable {ι : Type*}

theorem weighted_feature (V : Finset ι) (w b d f : ι → ℝ)
    (hw : ∀ k ∈ V, 0≤ w k) (hSum : ∑ k ∈ V, w k = 1)
    (hb : ∑ k ∈ V, w k*b k = 0) (hd : ∑ k ∈ V, w k*d k = 0)
    (hf : ∑ k ∈ V, w k*f k = 0)
    (hb2 : ∑ k ∈ V, w k*(b k)^2 ≤ width^2/4)
    (hd2 : ∑ k ∈ V, w k*(d k)^2 ≤ width^2/4)
    (hf2 : ∑ k ∈ V, w k*(f k)^2 ≤ width^2/4)
    (s u v : Bool) (x y z : ℝ) (j : Fin 8) :
    |(∑ k∈V, w k * realFeature (gram s (x+b k)) (gram u (y+d k)) (gram v (z+f k))
        (Pairs j).1 (Pairs j).2) -
       realFeature (gram s x) (gram u y) (gram v z) (Pairs j).1 (Pairs j).2| ≤
        ((L j : ℝ)-10000)/(Q : ℝ) := by
  let i := (Pairs j).1
  let l := (Pairs j).2
  have H : Pair i l := by dsimp [i,l]; fin_cases j <;> simp [Pairs,Pair]
  let F (k : ι) (t : ℝ) := feat (sg s) (sg u) (sg v) i l x (b k) y (d k) z (f k) t
  let D (k : ι) := featD (sg s) (sg u) (sg v) i l x (b k) y (d k) z (f k) 0
  let R (k : ι) := F k 1-F k 0-D k
  let A := realFeature (gram s x) (gram u y) (gram v z) i l
  have hF0 (k : ι) : F k 0 = A := by
    simp only [F,A,feat_eq _ _ _ _ _ H,seg,mul_zero,add_zero]
  have hF1 (k : ι) : F k 1 =
      realFeature (gram s (x+b k)) (gram u (y+d k)) (gram v (z+f k)) i l := by
    simp only [F,feat_eq _ _ _ _ _ H,seg,mul_one]
  have hD : ∑ k∈V, w k*D k = 0 := by
    simp only [D,featD_linear,mul_sub,mul_add,←mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ←Finset.sum_mul,hb,hd,hf,zero_mul,add_zero,sub_zero]
  have he : (∑ k ∈ V,w k * F k 1)-A = ∑ k∈V,w k*R k := by
    simp only [R,mul_sub,Finset.sum_sub_distrib,hF0,←Finset.sum_mul,hSum,one_mul,hD,sub_zero]
  have hFsum : (∑ k∈V,w k*realFeature (gram s (x+b k)) (gram u (y+d k))
      (gram v (z+f k)) (Pairs j).1 (Pairs j).2) = ∑ k∈V,w k*F k 1 := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hF1]
  change |(∑ k∈V,w k*realFeature (gram s (x+b k)) (gram u (y+d k)) (gram v (z+f k))
      (Pairs j).1 (Pairs j).2)-A| ≤ _
  rw [hFsum,he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ = ∑ k∈V,w k*|R k| := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [abs_mul,abs_of_nonneg (hw k hk)]
    _ ≤ ∑ k∈V,w k*((3:ℝ)^(i+l)*(((b k)^2+(d k)^2)*Sphere4D7Diff.budget i l/2+(f k)^2*(3/50))/2) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (feat_remainder _ _ _ (abs_sg s) (abs_sg u) (abs_sg v) i l H _ _ _ _ _ _) (hw k hk)
    _ = (3:ℝ)^(i+l)*((((∑ k∈V,w k*(b k)^2)+(∑ k∈V,w k*(d k)^2))*Sphere4D7Diff.budget i l/2+
        (∑ k∈V,w k*(f k)^2)*(3/50))/2) := by
      let c₀ : ℝ := (3:ℝ)^(i+l)*Sphere4D7Diff.budget i l/4
      let c₁ : ℝ := (3:ℝ)^(i+l)*(3/100)
      calc
        _ = ∑ k∈V, ((w k*(b k)^2)*c₀+(w k*(d k)^2)*c₀+(w k*(f k)^2)*c₁) := by
          apply Finset.sum_congr rfl
          intro k _
          dsimp [c₀,c₁]
          ring
        _ = (∑ k∈V,w k*(b k)^2)*c₀+(∑ k∈V,w k*(d k)^2)*c₀+
            (∑ k∈V,w k*(f k)^2)*c₁ := by
          simp only [Finset.sum_add_distrib,←Finset.sum_mul]
        _ = _ := by dsimp [c₀,c₁]; ring
    _ ≤ (3:ℝ)^(i+l)*((((width^2/4)+(width^2/4))*Sphere4D7Diff.budget i l/2+(width^2/4)*(3/50))/2) := by
      have hbudget := budget_nonneg i l
      gcongr
    _ = (width^2/8)*(3:ℝ)^(i+l)*(Sphere4D7Diff.budget i l+3/50) := by ring
    _ ≤ (31/(25*192^2):ℝ)*(3:ℝ)^(i+l)*(Sphere4D7Diff.budget i l+3/50) := by
      have hPi : Real.pi^2 ≤ (3.1416:ℝ)^2 :=
        pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le _
      have hh : width^2/8 ≤ (31/(25*192^2):ℝ) := by
        unfold width
        rw [div_pow]
        nlinarith only [hPi]
      have hbudget := budget_nonneg i l
      gcongr
    _ ≤ _ := cap j

theorem weighted_test_pos (V : Finset ι) (w b d f : ι → ℝ)
    (hw : ∀ k ∈ V, 0≤ w k) (hSum : ∑ k ∈ V, w k = 1)
    (hb : ∑ k ∈ V, w k*b k = 0) (hd : ∑ k ∈ V, w k*d k = 0)
    (hf : ∑ k ∈ V, w k*f k = 0)
    (hb2 : ∑ k ∈ V, w k*(b k)^2 ≤ width^2/4)
    (hd2 : ∑ k ∈ V, w k*(d k)^2 ≤ width^2/4)
    (hf2 : ∑ k ∈ V, w k*(f k)^2 ≤ width^2/4)
    (s u v : Bool) (x y z : ℝ) (W : D7Weight) (ε K : ℤ)
    (h : ∀ k ∈ V, 0 < w k → margin W <
        testReal W (gram s (x+b k)) (gram u (y+d k)) (gram v (z+f k)) s u v ε K) :
    0 < testReal W (gram s x) (gram u y) (gram v z) s u v ε K := by
  let F (j : Fin 8) (k : ι) :=
    realFeature (gram s (x+b k)) (gram u (y+d k)) (gram v (z+f k)) (Pairs j).1 (Pairs j).2
  let A (j : Fin 8) :=
    realFeature (gram s x) (gram u y) (gram v z) (Pairs j).1 (Pairs j).2
  let T (k : ι) := testReal W (gram s (x+b k)) (gram u (y+d k)) (gram v (z+f k)) s u v ε K
  let C := testReal W (gram s x) (gram u y) (gram v z) s u v ε K
  let E (j : Fin 8) := (∑ k∈V, w k * F j k)-A j
  have hE (j : Fin 8) : |E j| ≤ ((L j : ℝ)-10000)/(Q : ℝ) :=
    weighted_feature V w b d f hw hSum hb hd hf hb2 hd2 hf2 s u v x y z j
  let U := (W 8 : ℝ)*(((negBit s : ℝ)+(negBit u : ℝ))/2-(14-(negBit v : ℝ))/35) +
      (ε : ℝ)*((negBit s : ℝ)*(negBit u : ℝ)-(K : ℝ)/35)
  have hTk (k : ι) : T k = (∑ j : Fin 8,(W j.castSucc:ℝ)*F j k) + U := by
    dsimp [T,testReal,dual,F,U]
    ring
  have hC : C = (∑ j : Fin 8,(W j.castSucc:ℝ)*A j) + U := by
    dsimp [C,testReal,dual,A,U]
    ring
  have eqsum : (∑ k∈V, w k * (∑ j : Fin 8,(W j.castSucc : ℝ)*F j k)) =
      ∑ j : Fin 8,(W j.castSucc : ℝ)*(∑ k∈V,w k*F j k) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    ring
  have he : (∑ k∈V, w k*T k)-C = ∑ j : Fin 8, (W j.castSucc:ℝ)*E j := by
    calc
      _ = (∑ k∈V,w k*(∑ j : Fin 8,(W j.castSucc : ℝ)*F j k)) -
          (∑ j : Fin 8,(W j.castSucc:ℝ)*A j) := by
        simp only [hC,hTk,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hSum,one_mul]
        ring
      _ = _ := by
        rw [eqsum,←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [E]
        ring
  have hu : (∑ k∈V,w k*T k)-C ≤ margin W := by
    rw [he]
    apply (le_abs_self _).trans
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    unfold margin
    refine Finset.sum_le_sum (fun j _ => ?_)
    rw [abs_mul]
    convert mul_le_mul_of_nonneg_left (hE j) (abs_nonneg ((W j.castSucc:ℤ):ℝ)) using 1 <;> ring
  have hpos : 0 < ∑ k∈V, w k*(T k-margin W) := by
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
  have hx : (∑ k∈V,w k*(T k-margin W))=(∑ k∈V,w k*T k)-margin W := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hSum,one_mul]
  change 0< C
  linarith only [hu,hpos,hx]

end Sphere4D7Interp
end

-- Sphere4D7InterpolateGrid
section
open scoped BigOperators

namespace Sphere4D7InterpolateGrid

open Sphere4D7Layers Sphere4D7Dual Sphere4D7Error

theorem sound (σ : Bool) (W : D7Weight) (ε K : ℤ) :
    InterpolationSound σ W (margin W) ε K := by
  intro a b x y T hv
  let d := Sphere4D7Interp.width
  let V := (Finset.univ : Finset (Fin 3)).filter (fun i => 0< T.w i)
  let E (j i : Fin 3) := d*T.err i j
  have sumV (f : Fin 3 → ℝ) :
      ∑ i∈V, T.w i*f i = ∑ i,T.w i*f i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hz : T.w i = 0 := by
      apply le_antisymm _ (T.nonneg i)
      simpa [V,not_lt] using hi
    simp [hz]
  have one : ∑ i∈V,T.w i = 1 := by
    simpa only [mul_one,T.sum_w] using sumV (fun _ => 1)
  have zero (j : Fin 3) : ∑ i∈V,T.w i*E j i=0 := by
    rw [sumV]
    simp only [E,mul_left_comm (T.w _) d,←Finset.mul_sum,T.err_mean,mul_zero]
  have var (j : Fin 3) : ∑ i∈V,T.w i*(E j i)^2 ≤ d^2/4 := by
    rw [sumV]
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
  have htest : ∀ i∈V, margin W < testReal W
      (Sphere4D7Interp.gram a (d*y+E 0 i)) (Sphere4D7Interp.gram b (d*x+E 2 i))
      (Sphere4D7Interp.gram σ (d*(y-x)+E 1 i)) a b σ ε K := by
    intro i hi
    have hp : 0 < T.w i := (Finset.mem_filter.mp hi).2
    rw [v0,v2,v1]
    exact hv i hp
  exact Sphere4D7Interp.weighted_test_pos V T.w (E 0) (E 2) (E 1)
      (fun i _ => T.nonneg i) one (zero 0) (zero 2) (zero 1) (var 0) (var 2) (var 1)
      a b σ (d*y) (d*x) (d*(y-x)) W ε K (fun i hi _ => htest i hi)

end Sphere4D7InterpolateGrid
end

-- Sphere4D7PhaseFinal
section
open scoped BigOperators

namespace Sphere4D7PhaseFinal

open Sphere4Projection Sphere4Angles Sphere4D7Layers

theorem no_seven_of_layers
    (M : ℕ → Mask) (L : ℕ)
    (start : ∀ b c, M 0 b c = true) (finish : ∀ b c, M L b c = false)
    (step : ∀ r < L, StepSound (M r) (M (r+1)))
    (X : Finset (Fin 7 → ℝ))
    (hN : X.card=7*(7+3)/2+2)
    (hNorm : ∀ x∈X, ∑ a, (x a)^2=1)
    (h1 : ∀ a, ∑ x∈X, x a=0)
    (h2 : ∀ a b, ∑ x∈X, x a*x b=(X.card:ℝ)/7*delta a b)
    (h3 : ∀ a b c, ∑ x∈X, x a*x b*x c=0)
    (h4 : ∀ a b c e, ∑ x∈X, x a*x b*x c*x e =
      (X.card:ℝ)/(7*(7+2))*(delta a b*delta c e+delta a c*delta b e+delta a e*delta b c)) :
    False := by
  classical
  have hn : X.card = 37 := hN
  have e : (X.card : ℝ)=37 := by exact_mod_cast hn
  obtain ⟨θ,P⟩ := phase_of_finset X (by decide) hN hNorm h1 h2 h3 h4
  rw [e] at P
  refine exclude_mask_chain (fun i : X => i.val) θ ((Fintype.card_coe X).trans hn)
    (fun i => hNorm i.val i.property) ?_ ?_ ?_ ?_ P M L start finish step
  · exact fun a => (Finset.sum_coe_sort X (fun x => x a)).trans (h1 a)
  · intro a b
    exact (Finset.sum_coe_sort X (fun x => x a*x b)).trans (by rw [e] at h2; exact h2 a b)
  · exact fun a b c => (Finset.sum_coe_sort X (fun x => x a*x b*x c)).trans (h3 a b c)
  · intro a b c d
    exact (Finset.sum_coe_sort X (fun x => x a*x b*x c*x d)).trans (by rw [e] at h4; exact h4 a b c d)

end Sphere4D7PhaseFinal
end

-- Sphere4D7VerifiedBridge
section
open scoped BigOperators

namespace Sphere4D7VerifiedBridge

open Sphere4D7Layers Sphere4D7Core Sphere4D7Error
open Sphere4D7Stages Sphere4Projection

private theorem node_gram (s : Bool) (h : ℕ) :
    Sphere4D7GridScore.gridValue s h = gram s h := by
  unfold Sphere4D7GridScore.gridValue Sphere4Rotate.δ192 gram
  rw [mul_comm (h : ℝ)]

private theorem signed_grid (s : Bool) (h : ℕ) :
    signed s h = Sphere4D7GridScore.signedF s h := by
  funext i
  rw [signed_eq]
  rfl

theorem bridge : Bridge := by
  intro M ma mb σ k cut wp wm bits ok
  apply cellSound_from_grid M σ k (finW wp) (finW wm) cut
      (margin (finW wp)) (margin (finW wm))
  · intro a b h l j hh hl hj he
    have hs := (cell_scores ma mb σ k.val cut wp wm a b h.val l.val j ok l.isLt hj he
      (bits a h hh) (bits b l hl)).1
    rw [signed_grid,signed_grid,signed_grid] at hs
    have h := Sphere4D7GridScore.grid_score_sound (finW wp) a b σ h.val l.val j
      h.isLt l.isLt (by have hk := k.isLt; omega) 1000000000 cut hs
    simpa only [node_gram] using h
  · intro a b h l j hh hl hj he
    have hs := (cell_scores ma mb σ k.val cut wp wm a b h.val l.val j ok l.isLt hj he
      (bits a h hh) (bits b l hl)).2
    rw [signed_grid,signed_grid,signed_grid] at hs
    have h := Sphere4D7GridScore.grid_score_sound (finW wm) a b σ h.val l.val j
      h.isLt l.isLt (by have hk := k.isLt; omega) (-1000000000) (cut+1) hs
    simpa only [node_gram] using h
  · exact Sphere4D7InterpolateGrid.sound σ (finW wp) 1000000000 cut
  · exact Sphere4D7InterpolateGrid.sound σ (finW wm) (-1000000000) (cut+1)

theorem no_seven (ss : List Stage)
    (accepted : allCertified ss = true) (covered : coverage ss = true)
    (X : Finset (Fin 7 → ℝ))
    (hN : X.card=7*(7+3)/2+2)
    (hNorm : ∀ x∈X, ∑ a, (x a)^2=1)
    (h1 : ∀ a, ∑ x∈X, x a=0)
    (h2 : ∀ a b, ∑ x∈X, x a*x b=(X.card:ℝ)/7*delta a b)
    (h3 : ∀ a b c, ∑ x∈X, x a*x b*x c=0)
    (h4 : ∀ a b c e, ∑ x∈X, x a*x b*x c*x e =
      (X.card:ℝ)/(7*(7+2))*(delta a b*delta c e+delta a c*delta b e+delta a e*delta b c)) :
    False := by
  obtain ⟨M,L,start,finish,next⟩ := chain_sound ss bridge accepted covered
  exact Sphere4D7PhaseFinal.no_seven_of_layers M L start finish next X hN hNorm h1 h2 h3 h4

end Sphere4D7VerifiedBridge
end

namespace Sphere4D7Witness
open Sphere4D7Core Sphere4D7Stages
private def iw (w i : ℕ) : ℤ := (((w >>> (37 * i)) % 137438953472 : ℕ) : ℤ) - 68719476736
private def mk (s : Bool) (k : ℕ) (cut : ℤ) (w : ℕ) : Cell :=
  ⟨s,k,cut,iw w,fun i => iw w (9+i)⟩
def ma00 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def mb00 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def w000 : ℕ := 0x20707b933d000dde3307f8fe35a03fccf12e1e0345a533b002f10e2a8000000003fd7b739a2015b7ca86fc46536007ffaedafbc03717fe32019db39acfe6288fef80000000040125d54be00be7e5a6feed904f2
private def w100 : ℕ := 0x206f5ba8fd0011326db7f8ff3a3fbfce45e88e034854cf9002d8e1878000000003fd5eb616e014189c3efc46536007ffd27dee40374bbb3e01ab327e8fe64afd4880000000040126e93c200a5a6ce4fee52879f
private def w200 : ℕ := 0x206528a1330000000007f8da17603fc9792c9e0343711a9001007d6b7ff577f183fea1e19c201239f0e6fc58f00407ff5c7ae7403cad293201af4f5e6fe4d9be197fe4be9fc40010b3416015531200ff2d0e3f3
private def w300 : ℕ := 0x2061523ea2ffeed43b17f8fbb2853fc64a7ff6032b9074f00183ff738000000003ff2423fa200f86d138fc6929fc6800000000403e9eefba01f600166fe4e6caa77fe87730fc00350cdee00de5749eff07bae61
private def w400 : ℕ := 0x20626cc2dcffe61a5357f910d6db3fc445459a031cd092300199a4af8000000003ff6018a4e0113fa0d2fc684f04e800000000403f344f8a01facb1a8fe4ba51ca7fe3f412ec0008f532200f97c228ff100a111
private def w500 : ℕ := 0x206c53f6baffee13d357f91e9d163fc383b9f60327435a90000000007fe487d60bffc7a238e020264f58fc3c7d4c280005d2bf4038ad17ae01c5e3e26fe61777e6800000000401389a72200aad5c86fed9853c6
private def w600 : ℕ := 0x206b4daadafff26e17c7f923b8ee3fc544210e0328d92410000000007fe58c27bbffa610a5e01e6244d6fc4007f1c80008b1f340385894be01c4d7cdafe634ec3c80000000040132f0eb2009f16e52fed9e2b78
private def w700 : ℕ := 0x205e52ebcd0000000007f95085423fc76de99e03179f6a2ffe45e3697fd77b4b83ffec4c65e019c4f1a8fc72f1e467ffda9766c03894e74601b9b6e20fe63bfbd7800000000401036c5c2007380732fef5e361a
private def w800 : ℕ := 0x204aec8c890023acd777fa126ccdbfcf91c33e02e58de5cfffba14f37fe9c8c2c3fe8d0d9aa00a21061afca09bd417fef9967d40373370a20164ee926fe6194bc4800000000400d18fbaa00cc52a86ff4049f22
private def w900 : ℕ := 0x20411a473700341fca17fad800203fd393f10202ab8474d0000000007fec60a843fe3d7d1c6005c57f26fcb1f2bb97fea54409403681f8e20143da216fe61422ba800000000400bde096a00eef77d4ff5d2987f
private def g00a0 := [mk false 113 7 w000,
  mk false 114 7 w000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g00a0ok : g00a0.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a1 := [mk false 115 7 w000,
  mk false 116 7 w000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a1ok : g00a1.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a2 := [mk false 117 7 w100,
  mk false 118 7 w100]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a2ok : g00a2.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a3 := [mk false 119 7 w100,
  mk false 120 7 w100]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a3ok : g00a3.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a4 := [mk false 121 7 w100,
  mk false 122 7 w100]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g00a4ok : g00a4.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a5 := [mk false 123 7 w100,
  mk false 124 7 w100]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a5ok : g00a5.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a6 := [mk false 125 7 w100,
  mk false 126 7 w100]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a6ok : g00a6.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a7 := [mk false 127 7 w100,
  mk false 128 7 w100]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a7ok : g00a7.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a8 := [mk false 129 7 w100,
  mk false 130 7 w100]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g00a8ok : g00a8.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a9 := [mk false 131 7 w100,
  mk false 132 7 w100]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a9ok : g00a9.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a10 := [mk false 133 7 w100,
  mk false 134 7 w100]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a10ok : g00a10.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a11 := [mk false 135 7 w200,
  mk false 136 7 w200]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a11ok : g00a11.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a12 := [mk false 137 7 w200,
  mk false 138 7 w200]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g00a12ok : g00a12.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a13 := [mk false 139 7 w200,
  mk false 140 7 w200]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a13ok : g00a13.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a14 := [mk false 141 7 w200,
  mk false 142 7 w200]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a14ok : g00a14.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a15 := [mk false 143 7 w200,
  mk false 144 7 w200]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a15ok : g00a15.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a16 := [mk false 145 7 w300,
  mk false 146 7 w300]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g00a16ok : g00a16.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a17 := [mk false 147 7 w300,
  mk false 148 7 w300]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a17ok : g00a17.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a18 := [mk false 149 7 w400,
  mk false 150 7 w400]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a18ok : g00a18.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a19 := [mk false 151 7 0x20623b11b0ffe2d0dfc7f9122231bfc38557fe0319c1dcf001941a538000000003ff7d479a201178ec86fc661383880004e58e403fbd169e0200a54cefe49cc5d87fe2a9a99400000000200fd6e670ff0e4e37b,
  mk true 108 1 w500]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a19ok : g00a19.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a20 := [mk true 109 1 w500,
  mk true 110 1 w500]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g00a20ok : g00a20.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a21 := [mk true 111 1 w600,
  mk true 112 1 w600]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a21ok : g00a21.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a22 := [mk true 113 1 w600,
  mk true 114 1 w600]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a22ok : g00a22.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a23 := [mk true 115 1 w600,
  mk true 116 1 w600]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a23ok : g00a23.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a24 := [mk true 117 1 w600,
  mk true 118 1 w600]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g00a24ok : g00a24.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a25 := [mk true 119 1 w600,
  mk true 120 1 w600]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a25ok : g00a25.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a26 := [mk true 121 1 w600,
  mk true 122 1 w600]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a26ok : g00a26.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a27 := [mk true 123 1 w600,
  mk true 124 1 w600]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a27ok : g00a27.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a28 := [mk true 125 1 w600,
  mk true 126 1 w600]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g00a28ok : g00a28.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a29 := [mk true 127 1 w600,
  mk true 128 1 w600]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a29ok : g00a29.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a30 := [mk true 129 1 w700,
  mk true 130 1 w700]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a30ok : g00a30.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a31 := [mk true 131 1 w700,
  mk true 132 1 w700]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a31ok : g00a31.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a32 := [mk true 133 1 w700,
  mk true 134 1 w700]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g00a32ok : g00a32.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a33 := [mk true 135 1 w700,
  mk true 136 1 w700]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a33ok : g00a33.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a34 := [mk true 137 1 w700,
  mk true 138 1 w700]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a34ok : g00a34.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a35 := [mk true 139 1 w700,
  mk true 140 1 w800]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a35ok : g00a35.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a36 := [mk true 141 1 w800,
  mk true 142 1 w800]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g00a36ok : g00a36.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a37 := [mk true 143 1 w800,
  mk true 144 1 w900]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a37ok : g00a37.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a38 := [mk true 145 1 w900,
  mk true 146 1 0x203b53a285003ac10a57fb5600303fd51375660283c1f0b0000000007fec201d53fe3ae517a004401894fcbedbdae7fe79dd6d4036143332013267bcefe61541f5800000000400af9a6de00ff7f682ff6efbbcd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a38ok : g00a38.all (cellCertified ma00 mb00) = true := by decide +kernel
private def g00a39 := [mk true 147 1 0x203787df8b003e7e5b87fbab4431bfd5bf80e20267b79e90000000007febb7d5cbfe3d4fee60037b805efcc3eb4867fe61c403c035cf6af20128703eefe616f26c800000000400a96d4720109d6b1eff77aaa41]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g00a39ok : g00a39.all (cellCertified ma00 mb00) = true := by decide +kernel
def stage00 : Stage := ⟨0xffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffff,ma00,mb00,g00a0 ++ g00a1 ++ g00a2 ++ g00a3 ++ g00a4 ++ g00a5 ++ g00a6 ++ g00a7 ++ g00a8 ++ g00a9 ++ g00a10 ++ g00a11 ++ g00a12 ++ g00a13 ++ g00a14 ++ g00a15 ++ g00a16 ++ g00a17 ++ g00a18 ++ g00a19 ++ g00a20 ++ g00a21 ++ g00a22 ++ g00a23 ++ g00a24 ++ g00a25 ++ g00a26 ++ g00a27 ++ g00a28 ++ g00a29 ++ g00a30 ++ g00a31 ++ g00a32 ++ g00a33 ++ g00a34 ++ g00a35 ++ g00a36 ++ g00a37 ++ g00a38 ++ g00a39⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage00_ok : stageCertified stage00=true := by
  simp only [stageCertified,stage00,List.all_append,Bool.true_and,g00a0ok,g00a1ok,g00a2ok,g00a3ok,g00a4ok,g00a5ok,g00a6ok,g00a7ok,g00a8ok,g00a9ok,g00a10ok,g00a11ok,g00a12ok,g00a13ok,g00a14ok,g00a15ok,g00a16ok,g00a17ok,g00a18ok,g00a19ok,g00a20ok,g00a21ok,g00a22ok,g00a23ok,g00a24ok,g00a25ok,g00a26ok,g00a27ok,g00a28ok,g00a29ok,g00a30ok,g00a31ok,g00a32ok,g00a33ok,g00a34ok,g00a35ok,g00a36ok,g00a37ok,g00a38ok,g00a39ok]
def ma01 : ℕ := 0xffffffffffffffffffffffffffff8000000001ffffffffffffffffffff0000000003ffffffffffffffffffffffffffff
def mb01 : ℕ := 0xfffffffffffffffffffffffffff0000000001ffffffffffffffffffffff0000000001fffffffffffffffffffffffffff
private def w001 : ℕ := 0x2065aa41ceffcbe0fa37f9c5fad03fbff1a35602d8a1291001b1db178001c888ec0000000020156df64efc72535237febaecce40380d6caa01532b968fe5ae3614800000000401013888200c9d4baaff18b1d11
private def w101 : ℕ := 0x20678a969effc752a047f9edfc113fbf74c57602ca40cdd001c906238001d15a0400000000201682c67efc6962c807fe60d3f5c036174e1a012470df0fe5d219af800000000400fce47ea00eefd1d0ff264e663
private def w201 : ℕ := 0x20301b1f050037986107fc225e993fd623f4de0240a28b30000000007ff0d73abbfeb742f6e00048cd98fc4e7b9f47fd74fd03c030d8ecd600ab5a892fe635da8c800000000400f699b5201940d898ff5bee316
private def w301 : ℕ := 0x201a3f2585001edbb797fd1d6588bfd4a9ed1601ecf3ed300000000080056edf640057bad9dff4e19714fc4e4f8357fd43b7edc02fd5835e00922b7d8fe644517a800000000400f04fa4601a0f0d70ff647cec3
private def g01a0 := [mk false 112 7 0x206ffa4c56fffe1e4bb7f8f3e3f0bfc7796a7e0339ad59b0000000007fe0f83463ff1cabbd601fc90d28fc562f1777ff8b5a0a403760ac2e01963ad36fe609b7f0800000000401166bb2a00c4c949efefbe9fce,
  mk false 152 7 w001]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g01a0ok : g01a0.all (cellCertified ma01 mb01) = true := by decide +kernel
private def g01a1 := [mk false 153 7 w001,
  mk false 154 7 w001]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g01a1ok : g01a1.all (cellCertified ma01 mb01) = true := by decide +kernel
private def g01a2 := [mk false 155 7 w101,
  mk false 156 7 w101]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g01a2ok : g01a2.all (cellCertified ma01 mb01) = true := by decide +kernel
private def g01a3 := [mk false 157 7 0x206a0fe3f8ffc75951c7fa1b0013bfc19ac99602c5a2a55001d3e6ad8002882d4c00000000201724a4eefd719fbf880028fc07c03b8281ee01f94c686fe615e1317ff677ead3ffe033cf2000000000ff88081b0,
  mk false 158 7 0x206ad953b4ffc5c0ae57fa2e3dfa3fc19795aa02bfa6ecb001d9771180026809c400000000201796585afd8f834f08001286d2c03b16d96201f0fc790fe628ba9a7ff6328f8bffc4178ce000000000ff9f3e174]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g01a3ok : g01a3.all (cellCertified ma01 mb01) = true := by decide +kernel
private def g01a4 := [mk false 159 7 0x206b9abe34ffc42c9dd7fa428ca03fc19f3fde02b9870a3001ddf3b58002487fe4000000002017febbe2fdae88366800000000403a9a8bde01e9cdc1cfe644847b7ff65c50d3ffabd8781fffaf97f6ffb548696,
  mk true 107 1 0x206ca8da26ffe9688c67f90a1e2d3fc17883e203271de390000000007fe3fec76bffda78bfe020f1e288fc563c97a7ffd43092c038e36be601baed50efe5f904df8000000004011e5579200b0c65acfef0004ef]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g01a4ok : g01a4.all (cellCertified ma01 mb01) = true := by decide +kernel
private def g01a5 := [mk true 148 1 w201,
  mk true 149 1 w201]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g01a5ok : g01a5.all (cellCertified ma01 mb01) = true := by decide +kernel
private def g01a6 := [mk true 150 1 w201,
  mk true 151 1 w301]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g01a6ok : g01a6.all (cellCertified ma01 mb01) = true := by decide +kernel
private def g01a7 := [mk true 152 1 w301,
  mk true 153 1 0x2011ab27f7002336d697fdd364573fd6bb49ee01b52442b000000000800800557c008bcb479ff1ecfd92fc4e09e007fd25cc5b402f16daf60081a9956fe65220e8800000000400eba646601a6d6094ff697d776]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g01a7ok : g01a7.all (cellCertified ma01 mb01) = true := by decide +kernel
private def g01a8 := [mk true 154 1 0x200df915f30025960417fe3044253fd79ef06a0197d079500000000080086bee0c009fb3f1dff110cceafc4dde6f37fd17bac3c02eb0e17600797931efe65a9b93800000000400e92a62e01a8eadbaff6bc5c96,
  mk true 155 1 0x200a4f3d5500284e91e7fe9293a9bfd8881a3a017881c6500000000080087c96dc00b0d7badff064fa40fc4dac79d7fd0a43cfc02e44a8da007145b58fe6648856800000000400e68a8c201aa5788eff6de84d2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g01a8ok : g01a8.all (cellCertified ma01 mb01) = true := by decide +kernel
def stage01 : Stage := ⟨0xffffffffff0000000001ffffffffffffffffffffffffffff,0xfffffffffff0000000000fffffffffffffffffffffffffff,ma01,mb01,g01a0 ++ g01a1 ++ g01a2 ++ g01a3 ++ g01a4 ++ g01a5 ++ g01a6 ++ g01a7 ++ g01a8⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage01_ok : stageCertified stage01=true := by
  simp only [stageCertified,stage01,List.all_append,Bool.true_and,g01a0ok,g01a1ok,g01a2ok,g01a3ok,g01a4ok,g01a5ok,g01a6ok,g01a7ok,g01a8ok]
def ma02 : ℕ := 0xffffffffffffffffffffffffffff000000000001ffffffffffffffff000000000001ffffffffffffffffffffffffffff
def mb02 : ℕ := 0xffffffffffffffffffffffffffe000000000001ffffffffffffffffff000000000000fffffffffffffffffffffffffff
private def w002 : ℕ := 0x2083e21aa30054ed5287f9545a6d3fe6290aa603644cf3d0000000007fcfcbb3d3fbce1705601deb21e6fc849dcba7fc2cc50e404143a43200cd55020fe047b6d780000000040105d9e2a024613346ff7df3e22
private def w102 : ℕ := 0x2081ec291b003bc05307f9001db1bfdbdef3fe0366122810000000007fd08a2b0bfca8f7206021b4cecefc8431ff37fcbc171c404043b97e00f2e1248fe105357b80000000040105d87d602096173eff6cdfb5f
private def w202 : ℕ := 0x2071cdcca2ffbed48487fad23ae8bfc3a2fff202978fd17001f324ef8000000003ffbf4240e01a9726e6fe8698f577ffbd1456c033b21e8a01ba4b494fe81f7ccf8000000003ff5781295ff90c2a9d0035a7894
private def w302 : ℕ := 0x2072e9a56effbb2352f7fb125b283fc44b208e0286f0bf7001ef489c8000000003ffc14496601adea73cfedac6b387ff712efc403095548e0196fb8aafe8d3cbde8000000003ff129a259ff97f712b007774b3a
private def w402 : ℕ := 0x200ad13f7d0021c9fd47fe54e0ea3fd8d7cada0190f09ff000000000800f1e3ec400d82c959fedb1ba62fc494d5527fcf9eb6d402badd78e005514158fe6b77c7e800000000400d99cb520187a8444ff68461d9
private def g02a0 := [mk false 69 6 w002,
  mk false 70 6 w002]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g02a0ok : g02a0.all (cellCertified ma02 mb02) = true := by decide +kernel
private def g02a1 := [mk false 71 6 0x20830f5d030050278977f93b1cfd3fe3d101220366851310000000007fcff55fb3fc013bdd201eabc70efc885fb447fc771e014040c38c1e00e05f5e8fe0a560f480000000040102be0660224de42eff77dbcc6,
  mk false 72 6 0x2082ba9ea3004ed16047f92fcf193fe30c2ade03681decd0000000007fd0047ebbfc121480a01ee5042afc7cd35227fc932302c0407dccb600e88fdf8fe0d6e21a8000000004010bf16ee021e2053eff6c9b282]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g02a1ok : g02a1.all (cellCertified ma02 mb02) = true := by decide +kernel
private def g02a2 := [mk false 73 6 w102,
  mk false 74 6 w102]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g02a2ok : g02a2.all (cellCertified ma02 mb02) = true := by decide +kernel
private def g02a3 := [mk false 75 6 0x2081673327003ab62f77f8ef066b3fdb0cfe2e03692f4b90000000007fd0afea53fcbdfd666021e47594fc700d81d7fcf8247bc03fc0462601048cb2efe169bc2f80000000040115a656a01f8a8430ff57ded29,
  mk false 76 6 0x208116713500391c6a27f8e5408c3fda3d752a036a334df0000000007fd0c86353fcd0dbe2a02224350efc6873f8f7fcc39ce2c03f40da0600f070174fe15a29e28000000004011983ade021129c90ff5ae7ebc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g02a3ok : g02a3.all (cellCertified ma02 mb02) = true := by decide +kernel
private def g02a4 := [mk false 160 7 w202,
  mk false 161 7 w202]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g02a4ok : g02a4.all (cellCertified ma02 mb02) = true := by decide +kernel
private def g02a5 := [mk false 162 7 w302,
  mk false 163 7 w302]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g02a5ok : g02a5.all (cellCertified ma02 mb02) = true := by decide +kernel
private def g02a6 := [mk true 69 2 0x2066814226ff7a18c8c7f8474636bf9384d47203043feef0000000007fe0ffb53403034021a0325e661cfc431ff258023e741ac0365d085e026c3c158fe8be3e0f8000000004010bfbfe9ff5c593f4fe871377b,
  mk true 156 1 w402]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g02a6ok : g02a6.all (cellCertified ma02 mb02) = true := by decide +kernel
private def g02a7 := [mk true 157 1 w402,
  mk true 158 1 w402]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g02a7ok : g02a7.all (cellCertified ma02 mb02) = true := by decide +kernel
def stage02 : Stage := ⟨0xffffffff000000000000ffffffffffffffffffffffffffff,0xfffffffff0000000000007ffffffffffffffffffffffffff,ma02,mb02,g02a0 ++ g02a1 ++ g02a2 ++ g02a3 ++ g02a4 ++ g02a5 ++ g02a6 ++ g02a7⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage02_ok : stageCertified stage02=true := by
  simp only [stageCertified,stage02,List.all_append,Bool.true_and,g02a0ok,g02a1ok,g02a2ok,g02a3ok,g02a4ok,g02a5ok,g02a6ok,g02a7ok]
def ma03 : ℕ := 0xfffffffffffffffff80fffffffff0000000000001ffffffffffffff0000000000001ffffffffe03fffffffffffffffff
def mb03 : ℕ := 0xffffffffffffffffffffffffffe0000000000003ffffffffffffffff8000000000000fffffffffffffffffffffffffff
private def w003 : ℕ := 0x2088044bad005bd83c37f9bfa7733feb91f1460351410310000000007fce3228c3fb508d76a01d7207b2fc76755e97fb1d60804043178806008861acafdefaffb880000000040110ec3e602bdbb6d0ff9380724
private def w103 : ℕ := 0x20868f04930058a05107f991f5aebfe944cff2035a4a7c10000000007fce984babfb85af06a01ddfaef6fc7e7fe6c7fbb0cabd4041f368ca00ac61f14fdfb347158000000004010a362c2027c07494ff883818d
private def w203 : ℕ := 0x2073ad4498ff6989a177f8099d4f3f8a602e3a02ff48df10000000007fd366a24c030835bca03f2d885cfc77d2f4f7fb3b5cea4042e71c7e009053e00fdf2019f28000000004010f6fc0602b04f134ff90ecde0
private def w303 : ℕ := 0x206a5153ceff6c89b617f82949a5bf8d6b8a7202feec10b0000000007fdc62f554033e82b8a037a20148fc40b788380261b3df4034291f5a02658473efe9520fb9800000000401003efe1ff3253258fe802aabe
private def g03a0 := [mk false 50 6 0x20755f107d007f412067fa57b6203ffbae95220344f4c8d0000000007fe68b4123facccb09a0078bad70fc31dcf49803687e3f4026c6cb72025285748fed2b1ac4800000000400d1b3755fe41d9cf4fe50db199,
  mk false 62 6 w003]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g03a0ok : g03a0.all (cellCertified ma03 mb03) = true := by decide +kernel
private def g03a1 := [mk false 63 6 w003,
  mk false 64 6 w003]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g03a1ok : g03a1.all (cellCertified ma03 mb03) = true := by decide +kernel
private def g03a2 := [mk false 65 6 w003,
  mk false 66 6 w103]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g03a2ok : g03a2.all (cellCertified ma03 mb03) = true := by decide +kernel
private def g03a3 := [mk false 67 6 w103,
  mk false 68 6 w103]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g03a3ok : g03a3.all (cellCertified ma03 mb03) = true := by decide +kernel
private def g03a4 := [mk false 77 6 0x20820226a3003895a527f8f58c3d3fdaa0230e0367a9ac90000000007fd02b2d8bfcc80f4920228f2adafc7c5d2417fd381124403f2a21e6011267b64fe1baf6fe8000000004010a8771201d5f8624ff58ec44f,
  mk false 78 6 0x2081a9acd90036e209b7f8ebd0873fd9c7a0f603689113f0000000007fd04ab4fbfcdbc8d0a022cd77f2fc735ef3e7fd57706b403eec843e011b94782fe1ecfc6580000000040111995fa01cc7347aff4efcf64]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g03a4ok : g03a4.all (cellCertified ma03 mb03) = true := by decide +kernel
private def g03a5 := [mk false 79 6 0x208151aa2d00352c4f27f8e259cdbfd8f012fe0369623770000000007fd06b27a3fcef7d1a20230b4db0fc6b31edd7fd77b6bd403eb1176a012503b66fe21f0528800000000401180365601c226268ff457df6d,
  mk true 45 2 0x1fdec92a290000000007f9e029e13fcb3c1716030cd6fceffef65b95807377df8403c591075fb61c5128fc42659328038d7a28402578021a0257254b2fedc2134c800000000400b7e7a39fe1c31f0cfe57badc0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g03a5ok : g03a5.all (cellCertified ma03 mb03) = true := by decide +kernel
private def g03a6 := [mk true 57 2 0x2076ffe9bcff59b50e17f7e80fd93f8308017202f691f7f0000000007fcf2518ec035141faa0447b4778fc3e6ff62803c6af5d402ed1ab7e02af6ce58febd4f6a7800000000400e4a5211fe5fa260efe4ea53e1,
  mk true 58 2 0x20771b6360ff5dac3c67f7ee40dcbf84b3d24202f8d3b390000000007fcf57f06c033760046043d95702fc3e9b1d9803c273a3c02f3a069e02b136a68febb79b7e800000000400e6b4db1fe656e324fe4f237bc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g03a6ok : g03a6.all (cellCertified ma03 mb03) = true := by decide +kernel
private def g03a7 := [mk true 59 2 0x2077367dd0ff61adb627f7f470bfbf8662bbbe02fb14d6f0000000007fcf8ac594031d2d6da043351d82fc430239b803bab0ab402fa4af7602b294e60feb99beec800000000400e3cfdf1fe6af581cfe530aa0b,
  mk true 60 2 0x20775112b4ff65b73df7f7fa7f873f88126fd202fd5c2c30000000007fcfbc78b40302a9e8a0428f532efc47920ab803b25cdfc0300fe88a02b3cb896feb7b6843800000000400e0baa49fe70b3456fe57280fc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g03a7ok : g03a7.all (cellCertified ma03 mb03) = true := by decide +kernel
private def g03a8 := [mk true 62 2 w203,
  mk true 63 2 w203]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g03a8ok : g03a8.all (cellCertified ma03 mb03) = true := by decide +kernel
private def g03a9 := [mk true 64 2 w203,
  mk true 65 2 w303]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g03a9ok : g03a9.all (cellCertified ma03 mb03) = true := by decide +kernel
private def g03a10 := [mk true 66 2 w303,
  mk true 67 2 w303]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g03a10ok : g03a10.all (cellCertified ma03 mb03) = true := by decide +kernel
private def g03a11 := [mk true 68 2 0x206a1c24c6ff6cfe34e7f7e40ecd3f9030a92a0317df44b0000000007fe0afd01c03322ab2e034f6a748fc4171f1a8024aae8840352e02460265f1de6fe8ff7fc680000000040105c0845ff4925a2afe842f3e6,
  mk true 70 2 0x2069484b50ff74d24147f7f7c5d73f93641f3603199b0eb0000000007fe1c3d26c0305b969a0331247eafc4226151802318fb44035e83f0602637f352fe8bcebd9800000000401097b7e5ff5d22dfefe885bbd8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g03a11ok : g03a11.all (cellCertified ma03 mb03) = true := by decide +kernel
private def g03a12 := [mk true 71 2 0x20692cf056ff7901af47f800f6103f95084ef2031aab55d0000000007fe207616402eb5224e0324f6d04fc429979f80221a039c036488ae602614ab30fe897d4148000000004010b55851ff68c1ba2fe8afc521,
  mk true 72 2 0x206912549aff7d32fd97f809f619bf96ab872a031bc11cf0000000007fe24973d402d0b9b820318c9dd2fc431e46b802171b0e40369e729a02607d940fe87a5e498000000004010cf9d41ff71956b0fe8cef19f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g03a12ok : g03a12.all (cellCertified ma03 mb03) = true := by decide +kernel
def stage03 : Stage := ⟨0xfffffff0000000000000ffffffffe01fffffffffffffffff,0xffffffff80000000000007ffffffffdfffffffffffffffff,ma03,mb03,g03a0 ++ g03a1 ++ g03a2 ++ g03a3 ++ g03a4 ++ g03a5 ++ g03a6 ++ g03a7 ++ g03a8 ++ g03a9 ++ g03a10 ++ g03a11 ++ g03a12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage03_ok : stageCertified stage03=true := by
  simp only [stageCertified,stage03,List.all_append,Bool.true_and,g03a0ok,g03a1ok,g03a2ok,g03a3ok,g03a4ok,g03a5ok,g03a6ok,g03a7ok,g03a8ok,g03a9ok,g03a10ok,g03a11ok,g03a12ok]
def ma04 : ℕ := 0xfffffffffffffffc0001ffffffff0000000000001ffffffffffffff0000000000001ffffffff00007fffffffffffffff
def mb04 : ℕ := 0xffffffffffffff8c00ffffffffe0000000000003ffffffffffffffff8000000000000ffffffffe0063ffffffffffffff
private def w004 : ℕ := 0x20696a458900647f75f7fb1fcdcdbff9f4266a0311c1fa10011aa7bc8000000003fb2c80d99ffc82ac02fc49a0b2f803cee43bc02644cda60276fd560fedc79ad98001ba1b0400d906ca9fdfc92540fe42f2092
private def w104 : ℕ := 0x206a597a590001ced4c7fb1eba263fd926758202bad50d1008a57a47804f8a5303fb4f5780dff97d092efc4a52bd6803b1efe3c0262848aa026ca975cfedba35768001d7e6ec00d917715fe0965222fe4835c6f
private def g04a0 := [mk false 48 6 0x207574c9f1006d6b72f7fa6ff9a63ff6d8a09a0331855ef001a8c0a37ff7f55d03faaaf6b0a005abdf98fc299805d8009a7887c026c92076016208d30feaa293b18041ec388c039929d8dfe1279f70fe137315f,
  mk false 49 6 0x2075304d41006c6e2207fa63b7343ff5e2887603320b5e1001aff0c57ff8c3aedbfab8eef0a005d3831efc296a53c800b632d2c026c67062016b35d22feabda8e5803f19d08c037b8a451fe168a9fefe1643dc3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g04a0ok : g04a0.all (cellCertified ma04 mb04) = true := by decide +kernel
private def g04a1 := [mk false 80 6 0x207f031a23003151b8d7f8dcf6a23fd75fa75203675d3bb0000000007fd2c8c223fd217fcaa022312bf0fc63d51577fd98b72e403e78074e012ea84a6fe250de0a8000000004011dc785e01b727ce0ff3c74cbe,
  mk true 40 2 w004]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g04a1ok : g04a1.all (cellCertified ma04 mb04) = true := by decide +kernel
private def g04a2 := [mk true 41 2 w004,
  mk true 42 2 w104]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g04a2ok : g04a2.all (cellCertified ma04 mb04) = true := by decide +kernel
private def g04a3 := [mk true 43 2 w104,
  mk true 44 2 w104]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g04a3ok : g04a3.all (cellCertified ma04 mb04) = true := by decide +kernel
def stage04 : Stage := ⟨0xfffffff0000000000000ffffffff00003ffbffffffffffff,0xffffffff80000000000007fffffffe0021ffdfffffffffff,ma04,mb04,g04a0 ++ g04a1 ++ g04a2 ++ g04a3⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage04_ok : stageCertified stage04=true := by
  simp only [stageCertified,stage04,List.all_append,Bool.true_and,g04a0ok,g04a1ok,g04a2ok,g04a3ok]
def ma05 : ℕ := 0xffffffffffff3ffc0000ffffffff0000000000001ffffffffffffff0000000000001fffffffe00007ff9ffffffffffff
def mb05 : ℕ := 0xffffffffff07ff8c00ffffffffe0000000000003ffffffffffffffff8000000000000ffffffffe0063ffc1ffffffffff
private def g05a0 := [mk false 111 7 0x206c9d64fb0000000007f90063a0bfc892879603399a3dd001dd90257ff80100bbfe689a6ba018013ebcfc56329c07ff7c0b67403766aeb6019115b8efe5f5df5880000000040115b813200cc02acafefe67be4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g05a0ok : g05a0.all (cellCertified ma05 mb05) = true := by decide +kernel
def stage05 : Stage := ⟨0xfffffff0000000000000fffffffe00003ff8ffffffffffff,0xffffffff80000000000007fffffffe0021ffc0ffffffffff,ma05,mb05,g05a0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage05_ok : stageCertified stage05=true := by
  simp only [stageCertified,stage05,List.all_append,Bool.true_and,g05a0ok]
def ma06 : ℕ := 0xffffffffffff3ffc0000fffffffe0000000000001ffffffffffffff0000000000000fffffffe00007ff9ffffffffffff
def mb06 : ℕ := 0xffffffffff07ff8c00ffffffffe0000000000003ffffffffffffffff8000000000000ffffffffe0063ffc1ffffffffff
private def w006 : ℕ := 0x20056d6fa7002b9a1e57ff37ca653fdb25e482014785389000000000800cc8105c00bca4ef9fedf2c72afc55d18fc7fccb4208c028c4ba3a003d3099efe7529778800000000400dd9b752017eae334ff64c51bb
private def g06a0 := [mk false 81 6 0x207c1cf95b00346e5f57f8da748bbfd8416052036a0a7210000000007fd5af1c13fd227e5e201fb8fb38fc56087ae7fdc165a0403e5d235e0139f52f6fe27cabfe8000000004012d79fae01ac93e16ff2d98d40,
  mk false 164 7 0x207778e6e6ffb5fecff7fbbd20683fc77359f2025ffcea10021e4fe28000000003ff78e074a01bb6ec19004d7999a7fdde47ca401c46a2ca00b55acaafed15add58000000003fdb854ee9fffdd601b01c7623a1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g06a0ok : g06a0.all (cellCertified ma06 mb06) = true := by decide +kernel
private def g06a1 := [mk true 39 2 0x20695bb6b90062c9cd87fb1807273ff92b65860313118d700116622f8000000003fb415f965ffce31a96fc42a28d8803d335e9c0265952fa02787c4c0fedc0c5b98001ecc9ec00e1a5b01fdfd29a56fe3d4c22d,
  mk true 46 2 0x203edddbf900413f5fe7fab72ebcbfe9b2baea030c78fe7000000000801f5872f3fe29bf7b5fe8efc4dcfc463ec248037d486940263cb83e025a5f532fed82155b800244c9c400dcdff39fe20cd788fe4fbc91d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g06a1ok : g06a1.all (cellCertified ma06 mb06) = true := by decide +kernel
private def g06a2 := [mk true 61 2 0x20768ff4f4ff6925ace7f7fd34f5bf8958609e02fec56df0000000007fd05f9b5402ed1bdf204165871efc4aaebac8000000004030dfba3201816130afe80c9086806f9e633405923a4f1fd9e46984fdc890e0a,
  mk true 73 2 0x2068393ec6ff80f1b637f811444fbf9809fca6031c025ef0000000007fe2fd853402ba1de720304fbbcafc430cf8f80208def94037241a16026066ac4fe850792c8000000004011378fe9ff7f691befe8dad684]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g06a2ok : g06a2.all (cellCertified ma06 mb06) = true := by decide +kernel
private def g06a3 := [mk true 159 1 w006,
  mk true 160 1 w006]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g06a3ok : g06a3.all (cellCertified ma06 mb06) = true := by decide +kernel
def stage06 : Stage := ⟨0xfffffff00000000000007ffffffe00003ff8ffffffffffff,0xffffffff80000000000007fffffffe0021ffc0ffffffffff,ma06,mb06,g06a0 ++ g06a1 ++ g06a2 ++ g06a3⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage06_ok : stageCertified stage06=true := by
  simp only [stageCertified,stage06,List.all_append,Bool.true_and,g06a0ok,g06a1ok,g06a2ok,g06a3ok]
def ma07 : ℕ := 0xffffffffffff3ffc00007ffffffe0000000000000fffffffffffffe0000000000000fffffffc00007ff9ffffffffffff
def mb07 : ℕ := 0xfffffffffe03ff80007fffffffe0000000000000fffffffffffffffe0000000000000ffffffffc0003ff80ffffffffff
private def w007 : ℕ := 0x2078baa5c1006919d6b7fa5a10683ff575e34a0338fa2ab00209874f7ff724e203fa888cc9a00804214afc1e7596c80368ef71c02725272202535b91cfed015067800000000400eca924dfe5000f9efe41d99d8
private def w107 : ℕ := 0x20859a7c51005faa7777f9eaa90b3fee236136034a89ba90000000007fd161d21bfb369e28601a455b8afc68b16f47faab95ea40441a14be0069c0234fde581fce80000000040126cf1ee02f55da56ff9603c51
private def w207 : ℕ := 0x2066163b8d005cadd087fb056b783ff79e258603185e01f00113de988000000003fb7dfc809ffc2398eafc3df997f80377ccb2c026b3957e025935f84fed465fb28002a3d9e400dfbeb51fe21c3852fe4eaca24
private def w307 : ℕ := 0x20cbf285a50015226fb7fa038b98bfd637e4ca0312925150000000007f84f6ff23fabc2c1fe05779aff4fc4cf65f5803d2075d402ddc4d8602afaa46afec2a1085800000000400d4b1199fe4bd4078fe543e6dc
private def g07a0 := [mk false 34 6 0x20704ce66d007cc82097fb5c9d043ffbbf2cb602e70eaa50000000007fff2368dbfaf408715fff0dd024fc24e611c80000000040278e4d4e0133a2d38fe9c3323c80519d57f40445aacd5fe022a47cfdfeb6292,
  mk false 35 6 0x207074e4f1007c002d97fb5d1ff4bffc51878202eaa09850000000007ffd558013faef74fd1fff4963dcfc263c696800000000402774c766013313724fe9cd61ee80516b7e240441f1d75fe0232c3cfe003f9d0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g07a0ok : g07a0.all (cellCertified ma07 mb07) = true := by decide +kernel
private def g07a1 := [mk false 36 6 0x20705ee113007ac28bc7fb5c72653ffcaa074602edf873b0000000007ffbd2d88bfaf15b349fff733a0cfc26b0eb080000000040275b65ba013276526fe9d7473c805155b6f4044026115fe01d9c70fe00eb7a4,
  mk false 37 6 0x207028598700796474c7fb5b2f4c3ffce8054602f124b910000000007ffa81c47bfaf5d70d9fff8f0b4efc27326cb800000000402743a6ba0131eaca0fe9e0d635805143992c043e7ddbdfe0175110fe019320e]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g07a1ok : g07a1.all (cellCertified ma07 mb07) = true := by decide +kernel
private def g07a2 := [mk false 38 6 0x20748ccf1f006d41def7fb1362164000000002032fa3ce9001be11577ff45c1b73fa284ef7a0018f9626fc283dc4b80000000040272dc0ea013184e2afe9ea5d518051301f44043c3f38dfe00eb1b0fe0293e32,
  mk false 47 6 0x20717c5b8f0071f04437fb1ab0273fff997f720325129bb00030ffb27feb26427bfac9e7cae0029f20b8fc29b0506800dcae264026be18f201780d9e4feadfd244803cb2ddb40360db0b1fe10fa7fcfe163a1c9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g07a2ok : g07a2.all (cellCertified ma07 mb07) = true := by decide +kernel
private def g07a3 := [mk false 51 6 w007,
  mk false 52 6 w007]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g07a3ok : g07a3.all (cellCertified ma07 mb07) = true := by decide +kernel
private def g07a4 := [mk false 59 6 w107,
  mk false 60 6 w107]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g07a4ok : g07a4.all (cellCertified ma07 mb07) = true := by decide +kernel
private def g07a5 := [mk false 61 6 w107,
  mk false 82 6 0x207b1915e70034485f17f8dc92b0bfd838131e0369944430000000007fd6e12a2bfd2c5833201f01858afc75b2ac67fdeec2b4403e1db8420142f7e96fe2a2f36080000000040113d080a018aa6ac8ff3e099a0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g07a5ok : g07a5.all (cellCertified ma07 mb07) = true := by decide +kernel
private def g07a6 := [mk true 38 2 0x207169390b005f6fd467fb0d14a6bffb0369f20324ae5150028565818000000003fa671b219fffbb0f1afc35fefbe803ef4ad1c027309d720283bb2bcfed7648d780025e8f3c00e4c3489fded877fefe35b4dcc,
  mk true 47 2 w207]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g07a6ok : g07a6.all (cellCertified ma07 mb07) = true := by decide +kernel
private def g07a7 := [mk true 48 2 w207,
  mk true 55 2 w307]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g07a7ok : g07a7.all (cellCertified ma07 mb07) = true := by decide +kernel
private def g07a8 := [mk true 56 2 w307,
  mk true 106 1 0x206796cb08fff08744e7f8f9e4b13fc3961766033209f950000000007fe7ea02a3ffc681c0a01c896198fc52ff7997ffdeb630c0394b4a7601c12cb48fe5eb90cc80000000040123c43f200b068532feebf95f5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g07a8ok : g07a8.all (cellCertified ma07 mb07) = true := by decide +kernel
def stage07 : Stage := ⟨0xffffffe00000000000007ffffffc00003ff8ffffffffffff,0xfffffffe00000000000007fffffffc0001ff807fffffffff,ma07,mb07,g07a0 ++ g07a1 ++ g07a2 ++ g07a3 ++ g07a4 ++ g07a5 ++ g07a6 ++ g07a7 ++ g07a8⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage07_ok : stageCertified stage07=true := by
  simp only [stageCertified,stage07,List.all_append,Bool.true_and,g07a0ok,g07a1ok,g07a2ok,g07a3ok,g07a4ok,g07a5ok,g07a6ok,g07a7ok,g07a8ok]
def ma08 : ℕ := 0xffffffffc3fe0fe000003ffffffe0000000000000fffffffffffffe0000000000000fffffff800000fe0ff87ffffffff
def mb08 : ℕ := 0xfffffffffc00fe00007fffffffc0000000000000fffffffffffffffe00000000000007fffffffc0000fe007fffffffff
private def w008 : ℕ := 0x2071eaecd300851dd467fb43a921bff638ae0e02cd7c6d5000000000800c6aa3fbfafee330dfff44818ceffaac9a08005bb46cc0260c8076000000000fe366e4d78096a6d0ac12ea6d7620151e6d6af5579ac1b
private def w108 : ℕ := 0x2073bc589300716584a7fafc61dec000000002033765f250018600577ff393d7a3fa2bf9b4a0015fc274fc1e374fe8000000004027e95e720136f89defe9ab154d80535061bc046499729fdff9db2efdf313230
private def w208 : ℕ := 0x207200dd6d006f78e5f7fb0a63afbfff28fa6a032d1e40f000da75b87fef8922fbfa8f86ffe001fd0d86fc18e3fea800bc382540278befda017187ba6fea71166780426c5bf403b73a1bdfe0cc5936fdfe31c74
private def g08a0 := [mk false 29 6 w008,
  mk false 30 6 w008]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g08a0ok : g08a0.all (cellCertified ma08 mb08) = true := by decide +kernel
private def g08a1 := [mk false 31 6 0x20717fe0bf00824e4897fb45d45b3ff7ba856e02d74f6ad0000000008008176bb3fafde7539fff662b7eefeb5f17480051ccb640260d0b9a000000000fe3725d8880974372b412edcd726014e55fc6f54f6b430,
  mk false 32 6 0x2071486e7d0080e456c7fb4678a7bff85c16aa02dbc457900000000080062358cbfafec5e51fff787088eff6e94d2805ec42e7c0261b1f9601e1cfb86fe87bc23c802e48445c0e7a2c63a01048c9daf580db373]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g08a1ok : g08a1.all (cellCertified ma08 mb08) = true := by decide +kernel
private def g08a2 := [mk false 33 6 0x20710f8fd9007f78f2b7fb46d1f1bff8eab39202dff5b8d00000000080044f3f9bfb0079ab5fff8b90aafc1aea8bc80000000040288a3bba013af202cfe96c6b918053df6e34047098cddfe01c32cefdee52b4f,
  mk false 39 6 w108]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g08a2ok : g08a2.all (cellCertified ma08 mb08) = true := by decide +kernel
private def g08a3 := [mk false 40 6 w108,
  mk false 41 6 w108]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g08a3ok : g08a3.all (cellCertified ma08 mb08) = true := by decide +kernel
private def g08a4 := [mk false 42 6 w108,
  mk false 43 6 w108]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g08a4ok : g08a4.all (cellCertified ma08 mb08) = true := by decide +kernel
private def g08a5 := [mk false 44 6 w108,
  mk false 45 6 w208]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g08a5ok : g08a5.all (cellCertified ma08 mb08) = true := by decide +kernel
private def g08a6 := [mk false 46 6 w208,
  mk false 83 6 0x207a0d38fb0030e48827f8d45a293fd6b2a7be03685fe3f0000000007fd824a75bfd52883e601ef8c43efc79b2abc7fe0b1795403deb83f2014bf22a0fe2d48e308000000004010c11146017a6842aff3d755db]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g08a6ok : g08a6.all (cellCertified ma08 mb08) = true := by decide +kernel
private def g08a7 := [mk false 165 7 0x207843097effb294dec7fc05dfdebfc890a2ae024fcb711001fac6878000000003ff7ec572201b7528490070713157fdadbd6440187076d600ad6a0bafee6b33568000000003fdcfc571dffffb7c4701c52462e,
  mk true 74 2 0x20685da200ff849fad47f817c15f3f999876c2031da334b0000000007fe32544b402a0e1bf602fb51aacfc48fa72180224daed403768fc26026e21d7efe8628cde800000000401138da65ff7538432fe8b53815]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g08a7ok : g08a7.all (cellCertified ma08 mb08) = true := by decide +kernel
def stage08 : Stage := ⟨0xffffffe00000000000007ffffff8000007e07f83ffffffff,0xfffffffe00000000000003fffffffc00007e003fffffffff,ma08,mb08,g08a0 ++ g08a1 ++ g08a2 ++ g08a3 ++ g08a4 ++ g08a5 ++ g08a6 ++ g08a7⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage08_ok : stageCertified stage08=true := by
  simp only [stageCertified,stage08,List.all_append,Bool.true_and,g08a0ok,g08a1ok,g08a2ok,g08a3ok,g08a4ok,g08a5ok,g08a6ok,g08a7ok]
def ma09 : ℕ := 0xfffffff800000fe000001ffffffe00000000000007ffffffffffffc0000000000000fffffff000000fe000003fffffff
def mb09 : ℕ := 0xfffffffffc00fe00003fffffffc0000000000000fffffffffffffffe00000000000007fffffff80000fe007fffffffff
private def g09a0 := [mk false 28 6 0x207212cc2100863a33b7fb450a03bff540a42602c6e1463000000000800f1284a3fb031dcc5fff29466eeffa395af8005ba159c026247626000000000fe35ff29f8096fd6ac412f28723a0150e44eaf554c4c2f,
  mk false 53 335 0xd5fa0e0010958a335e5b1c948e71abf41c001fdb0f0198caef29466357e838001abf41c00255ae700866afd07000845370764addeaad1ecd5fa0e000fb93192ff65ca6916d1abf41c000d5fa0e0012e748e6b4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g09a0ok : g09a0.all (cellCertified ma09 mb09) = true := by decide +kernel
private def g09a1 := [mk false 58 8 0x32a05f2000ee9932927818c43086bc4c6afe4df6a0bd15b0000000006ab4681b4bc5e18542ef1a30ef619502f90007641b628a4155bd7da9e32f16874f76d7ec4980000000034d32c993de627540e57dd8e7b56,
  mk false 84 6 0x20790e8a9b002de382f7f8d3cfe1bfd5a1ca7603665e7bb0000000007fd9364af3fd71bfb8201ecb2486fc6fe840a7fe133799403d76372e014c09608fe2ff550880000000040112e4de2017b98e28ff36a9b93]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g09a1ok : g09a1.all (cellCertified ma09 mb09) = true := by decide +kernel
private def g09a2 := [mk true 37 2 0x20739ba2cd006115dc67faf15f00bffa745936032e041c5002b41b388000000003fa40a9bda0010d8086fc3badaf48040738d24028151d560292ebc00fed3f7ba2800365752c00f4464b9fde1d7ce6fe2f1366f,
  mk true 53 175 0xd5fa0e00109594f99c5b1b021fc1abf41c001fdc5829f4caef3407c357e838001abf41c00255b40fba66afd070008453bdb47adddf68078d5fa0e000fb9c50f6565ca6de889abf41c000d5fa0e0012e7713812]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g09a2ok : g09a2.all (cellCertified ma09 mb09) = true := by decide +kernel
private def g09a3 := [mk true 54 2 0x20edb4ef4d0000000007f99771673fc9299f1203103e1b3000ea7e137f6da52eebf9feda7260726aff1afc3720187803afffa2c02d9e8622029ea0ef8febff0271800000000400e53325dfe638ee92fe4dd4b80,
  mk true 75 2 0x20692fcc9aff89986167f82c4c7a3f9c143f6a031d636e30000000007fe36d0ef40285a120e02f135e26fc4a58e608023d2993c0380a6ef6027de7236fe85f4d398000000004011c5f3f1ff73f14d4fe84ce40c]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g09a3ok : g09a3.all (cellCertified ma09 mb09) = true := by decide +kernel
private def g09a4 := [mk true 76 2 0x206868520eff8d111a97f8350a05bf9d7f193e031e0f9530000000007fe43219c402736a11a02df6ed88fc48e9d56802249f78c0384238060276ad232fe8382e868000000004011ca7fd1ff8195232fe88cb19d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g09a4ok : g09a4.all (cellCertified ma09 mb09) = true := by decide +kernel
def stage09 : Stage := ⟨0xffffffc00000000000007ffffff0000007e000001fffffff,0xfffffffe00000000000003fffffff800007e003fffffffff,ma09,mb09,g09a0 ++ g09a1 ++ g09a2 ++ g09a3 ++ g09a4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage09_ok : stageCertified stage09=true := by
  simp only [stageCertified,stage09,List.all_append,Bool.true_and,g09a0ok,g09a1ok,g09a2ok,g09a3ok,g09a4ok]
def ma10 : ℕ := 0xfffffff0000007c000000ffffffe00000000000007ffffffffffffc0000000000000ffffffe0000007c000001fffffff
def mb10 : ℕ := 0xfffffffff800f800000fffffffc0000000000000fffffffffffffffe00000000000007ffffffe000003e003fffffffff
private def w010 : ℕ := 0x20745734350061a17387fad80cf33ffb07636a033cf40590030a73fb8000000003fa0c1d57a0011c5ec8fc38b8b678042621df4028d3518202a1cb5c2fed13860a80040f6b6400fdf571dfdd29376cfe2686f3f
private def g10a0 := [mk false 27 6 0x207214244700888d2af7fb3ac0cc3ff348b3aa02bf0e51d0000000008013b94d13fb0ca6cf1ffefc513eee2805937800b19df2402530853e000c13038fe3c5993e80b82752cc15d4c437a00f3985a2f3b611855,
  mk false 85 6 0x20774ae399002ae7a867f8d087273fd46f06a2036481abb0000000007fdb146133fd98ab81e01e228b86fcd93acaf7fe541a3fc03cde6476014fa5828fe3226000800000000400bd2dc7a013252d5cff7982f70]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g10a0ok : g10a0.all (cellCertified ma10 mb10) = true := by decide +kernel
private def g10a1 := [mk true 35 2 w010,
  mk true 36 2 w010]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g10a1ok : g10a1.all (cellCertified ma10 mb10) = true := by decide +kernel
def stage10 : Stage := ⟨0xffffffc00000000000007fffffe0000003c000000fffffff,0xfffffffe00000000000003ffffffe000001e001fffffffff,ma10,mb10,g10a0 ++ g10a1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage10_ok : stageCertified stage10=true := by
  simp only [stageCertified,stage10,List.all_append,Bool.true_and,g10a0ok,g10a1ok]
def ma11 : ℕ := 0xffffffe0000007c0000007fffffe00000000000007ffffffffffffc0000000000000ffffffc0000007c000000fffffff
def mb11 : ℕ := 0xffffffffe000f800000fffffffc0000000000000fffffffffffffffe00000000000007ffffffe000003e000fffffffff
private def g11a0 := [mk false 26 20 0xd5fa0e001090ec07378114e6976c18eb7d539f8203623d0e1d6e5709f44b7612bf29fd8828e54c9c4a66afd0700083abf9fba40cf4425320bdd8c224f9636482786d4a29894eeadaa575feec7fc7e795af16f8,
  mk false 170 14 0xd5fa0e000edbcde22090ebc76a04a3b8730bddfc6146d70a4165720b0e24b9bbe540be4000d5fa0e0006afd0700076ad77aaf4882f8dece4e237424cecf9ea64f83f07518056f37307ef2a05f200073f8cae98]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g11a0ok : g11a0.all (cellCertified ma11 mb11) = true := by decide +kernel
private def g11a1 := [mk true 26 14 0xd5fa0e00107d44115b81e4fc3d0c104c803b1f14dd46a51501f9010a42ed46a73d22304690d5fa0e0006afd0700083db0a2e1c16d77e9ae0b2058478f51d73db58b6a8e012d254d08b61e15ace4066bb8df616,
  mk true 77 2 0x20681e93c4ff91a77cc7f84348713f9f513dfa031d558890000000007fe472810c0256f916a02d202cb2fc4a136bd80217dbf8c038afe2120276b7a5afe8179be48000000004011fd5045ff8d3c0b0fe8ab4e0f]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g11a1ok : g11a1.all (cellCertified ma11 mb11) = true := by decide +kernel
private def g11a2 := [mk true 105 1 0x2067cb8ee2ffeecb8ab7f8f5b89dbfc2e7eeae03325ae3b0000000007fe7b9dbbbffd251a4601d022a60fc4d65271800d8569bc03acf229a0219d6128fe6432dbe800000000401273cb8600329df78febd920fc,
  mk true 170 4 0xd5fa0e00100000000094f1d242f4695f860a9adec4c9dcffcc8a22892d3ad48bd42cd40be960600bfe46afd070007f99f373eca2efd91fa37e160450d8040002280000000049d6661e56a295432e4add7b0ad9]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g11a2ok : g11a2.all (cellCertified ma11 mb11) = true := by decide +kernel
def stage11 : Stage := ⟨0xffffffc00000000000007fffffc0000003c0000007ffffff,0xfffffffe00000000000003ffffffe000001e0007ffffffff,ma11,mb11,g11a0 ++ g11a1 ++ g11a2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage11_ok : stageCertified stage11=true := by
  simp only [stageCertified,stage11,List.all_append,Bool.true_and,g11a0ok,g11a1ok,g11a2ok]
def ma12 : ℕ := 0xffffffc0000007c0000007fffffe00000000000007ffffffffffffc0000000000000ffffffc0000007c0000007ffffff
def mb12 : ℕ := 0xffffffffe000f8000007ffffff80000000000000fffffffffffffffe00000000000003ffffffc000003e000fffffffff
private def g12a0 := [mk false 86 6 0x2076745651001dc73917f8c488b8bfcfb0a7d6035d50f270000000007fdc0cdac3fe0a4589601fe08f5efcf899f3d7fdf3786cc03cc61c1601325621afe2d9b34d800000000400a72eac20153dee4aff99a7831,
  mk false 166 7 0x2077a73568ffafb27547fc3eeca23fc9ad10ea02443417f001d72bea8000000003ff8e5896601a9e6f5100bcdd3ca7fd58ac27c01435eae6008d9e1e2fef9cbac4800169556bfdbacc5aa00000000101ef12d55]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g12a0ok : g12a0.all (cellCertified ma12 mb12) = true := by decide +kernel
private def g12a1 := [mk true 34 2 0x207485fbef00623f88e7fad409cf3ffb4cd8e6033fd422900319c3d38000000003f9fe6da4a0010ff56efc39f393a804356c08c028f09b4e02a813af0fed1840fd8003f5f70c00fb9e76dfdcb7bfe2fe24d33a6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g12a1ok : g12a1.all (cellCertified ma12 mb12) = true := by decide +kernel
def stage12 : Stage := ⟨0xfffffbc00000000000007fffffc0000003c0000003ffffff,0xfffffbfe00000000000001ffffffc000001e0007fbffffff,ma12,mb12,g12a0 ++ g12a1⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage12_ok : stageCertified stage12=true := by
  simp only [stageCertified,stage12,List.all_append,Bool.true_and,g12a0ok,g12a1ok]
def ma13 : ℕ := 0xffffffc0000007c0000003fffffe00000000000003ffffffffffff80000000000000ffffff80000007c0000007ffffff
def mb13 : ℕ := 0xffffffffc000f8000007ffffff80000000000000fffffffffffffffe00000000000003ffffffc000003e0007ffffffff
private def g13a0 := [mk false 25 32 0xd5fa0e00117cf9645f821de1f9447413db5a201280ace500000000097ccedbe5bea5e55b8cd5fa0e0006afd070008c85720d341630586ba40dda6f02fe93e6fb18000000004bb22ef9d1ee08c565a6afd07000,
  mk false 54 340 0xd5fa0e0010937b26f35b19dff169abf41c001fd60177a8cb0c57440357e838001abf41c002542e8e3186afd070008442bb0a32ddd8c46c8d5fa0e000fb691900b65d8e22ca1abf41c000d5fa0e0012db31a6de]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g13a0ok : g13a0.all (cellCertified ma13 mb13) = true := by decide +kernel
private def g13a1 := [mk false 57 10 0x32a05f2000ee2943d4b81d1a147dbc6b468525f5ba12b830000000006afa7c729bcda7a2242f050825379502f90007604c63d6c17b940b45e43dd896ef6f134c7280000000034f6e953fdea3e0bd857d262d72d,
  mk false 171 15 0xd5fa0e000ee3a0a835914ca17f54b06996e8de19928dad094b98be0afc3dd3376540be4000d5fa0e0006afd070007788d60dbc920e321f65c0b00672ed3e29ce7850179d6b588e3b5f8b2a05f20006afda995e]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g13a1ok : g13a1.all (cellCertified ma13 mb13) = true := by decide +kernel
private def g13a2 := [mk false 172 14 0xd5fa0e000eea1ae935917d39ebb4b90448af1e3377b30108c735099af20bab35e540be4000d5fa0e0006afd0700077c40e196c93191d82a6055c73deee348a8b584c6cf68c584180d1a32a05f20006afd07000,
  mk true 25 27 0xdbf2caae571f01687583a83d7d7e540be400247501539aa6b59bdd85c947d0e5b463c607d4d5fa0e0006bf98f41eb84c175edc24800b6bf2a05f20011fcf338c754a06494baedf9f36519f384645a6afd07000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g13a2ok : g13a2.all (cellCertified ma13 mb13) = true := by decide +kernel
private def g13a3 := [mk true 27 14 0xd5fa0e0011c49390e4821ee659fc7f091f6560285514c100000000096387a7963b04ae3140d5fa0e0006afd070008f356acd1c192f1c342485d48b24fe75da9cf8000000004ac8436299cd2945cbe6afd07000,
  mk true 51 184 0xd5fa0e001095d8506d5ac3b44961abf41c001fffcba49acb3d3f800357e838001abf41c0025410ce2246afd070008457843272db37e7238d5fa0e000fcaca28ed65eef20ad1abf41c000d5fa0e0012da58c8d7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g13a3ok : g13a3.all (cellCertified ma13 mb13) = true := by decide +kernel
private def g13a4 := [mk true 52 177 0xd5fa0e0010941fc7915ace865599abf41c002005dfab98cb50fc45e357e838001abf41c002564ed5c5c6afd0700084491d23cadb895c4e8d5fa0e000fce0760b165f99ce581abf41c000d5fa0e0012ec3dfa15,
  mk true 78 2 0x206a31c668ff973e3d47f843582ebfa11f68ae03212cb670000000007fe2c24bac0221498d602db4d2d8fc49ff5cd8020383b640390c147a02717e8bafe7e6c6478000000004011d4b52dff97b221afe8f08869]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g13a4ok : g13a4.all (cellCertified ma13 mb13) = true := by decide +kernel
private def g13a5 := [mk true 171 4 0xd5fa0e000ffcad25aa936523c004743482f7dba416b00f00000000095625cc8154ee30a3fd4ca1f7b386afd070007f5eb5df44934a3657a3d026720adf573f6eb8000000004b398b0cb6aa68ea788a2e8d6b1f,
  mk true 172 4 0xd5fa0e0010000000009775429b6c75893d609a3a4c2e36ffa56fda7929daed195579d39e2d6887f50d06afd070007fa9c81854b5a47da2e3e8b94456d3834f90980000000049dece51b2ac32100eeb0c0f0ba4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g13a5ok : g13a5.all (cellCertified ma13 mb13) = true := by decide +kernel
def stage13 : Stage := ⟨0xfffffb800000000000007fffff80000003c0000003ffffff,0xfffffbfe00000000000001ffffffc000001e0003fbffffff,ma13,mb13,g13a0 ++ g13a1 ++ g13a2 ++ g13a3 ++ g13a4 ++ g13a5⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage13_ok : stageCertified stage13=true := by
  simp only [stageCertified,stage13,List.all_append,Bool.true_and,g13a0ok,g13a1ok,g13a2ok,g13a3ok,g13a4ok,g13a5ok]
def ma14 : ℕ := 0xffffff8000000380000003fffffe00000000000003cfffffffffe780000000000000ffffff8000000380000003ffffff
def mb14 : ℕ := 0xffffff9fc000e0000003ffffff80000000000000ffcfffffffffe7fe00000000000003ffffff8000000e0007f3ffffff
private def w014 : ℕ := 0x206c7dc8a300e0499597f8c5b6a93f891d94b2016413b7900000000080f3a800d3fdb1ca21dff95c5432f19ab7fee8086d0a5740117fa24600659f48efe877beef80000000040ce62e5d60088d83f2f75d64cb8
private def w114 : ℕ := 0x20e9f8b4c500382e6127fc15be6f3ff2be0ada02cc17a7b00ef38fba8000000003f3080e69e03b3ee06cfc3d1fbfe8037553fa40282fb1960261d1282fecbeb08f80047f8d3400fc0bf25fe23c48fafe48b4f45
private def g14a0 := [mk false 19 5 w014,
  mk false 20 5 w014]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g14a0ok : g14a0.all (cellCertified ma14 mb14) = true := by decide +kernel
private def g14a1 := [mk false 87 6 0x2076875e44ffd8f6bc87f8a4b90ebfb886fb820333855010000000007fdb8d03f4002e14eae02ba1c388fcec909e87fe0491bfc03cfaf1c6013743bd0fe2cee148800000000400ac4a5b20150f862cff924ca10,
  mk false 108 7 0x20725e97f90006e88317f8c3329f3fc9446086034f0c3890000000007fdc7f387bfec78207e020fdc588fc5b6d28680056190f403a2ffb0e01ee74760fe60760d78000000004011ce70d2006e150fcfeda3181a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g14a1ok : g14a1.all (cellCertified ma14 mb14) = true := by decide +kernel
private def g14a2 := [mk false 169 16 0xd5fa0e000ed578e81291003828dca011707edde40313eb0a265f231b0e0f88aee540be4000d5fa0e0006afd07000770746aaec90e57e78253fc949a2eb3245a2e855bf215dd9107502332a05f20006afd07000,
  mk true 19 4 0x32a05f20011a4311c387c48ad85e3e19d54b85fc388f73700000000084d47fab530ca37ee266d8cd48e79502f90008cde10e4fbe83b1efd1f76d84e28fc82bda9080000000041998717658310bcac139af88f60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g14a2ok : g14a2.all (cellCertified ma14 mb14) = true := by decide +kernel
private def g14a3 := [mk true 20 4 0x32a05f20011a3436f947c4d60cee3e7e822429fe44d31b500000000083ffa7e77b089e1e3ae6dd770dd39502f90008cd5dd6113e868533f5fa6d63558fd790a91780000000041337cbb2d812bc748b39d792a36,
  mk true 28 29 0x1eeb8e5f7d6feef2a5b86493ba17e540be400231b82ecaed7d79130776ca5b9199abf41c000d5fa0e000f38452972b746db310437b45196b2a05f200115aa7161d6cb17d1b33bc0aec1a0d5fa0e0006afd07000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g14a3ok : g14a3.all (cellCertified ma14 mb14) = true := by decide +kernel
private def g14a4 := [mk true 33 12 0x17b88d74850000000007c1179913c5243b19123a01fb99b4e4277abea9e0a26169abf41c000d5fa0e000b996e33058000000003e6302061e2b371de7119c7c9963a71f3d8e4d4fafee064d5fa0e0006afd07000,
  mk true 49 2 w114]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g14a4ok : g14a4.all (cellCertified ma14 mb14) = true := by decide +kernel
private def g14a5 := [mk true 50 2 w114,
  mk true 163 78 0x32a05f2000cd83a767e3868364b09abf41c00326ac13f9d85859e7b3ca817c8002e33a3d9ee4267732659502f900066535eb4d9c3e3a5748d5fa0e00191c4c6274c31342b6f6540be400171c785f4523d670ea2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g14a5ok : g14a5.all (cellCertified ma14 mb14) = true := by decide +kernel
private def g14a6 := [mk true 164 77 0x32a05f2000cee87963437a1f649c1abf41c0032a05f200185f172ab6ca817c8002e40e9da7e446049c1f9502f900066c6be6831b9cc83c5cd5fa0e00194d81dcebc2d8535a86540be400175e0f83b9238ce3202,
  mk true 169 5 0xd5fa0e000feb9929d28c35987e246dd9086a9e181bebfd00000000099d92c17354983ac5f91f50670fa6afd070007ef55bd9a4652930cf6393d40e12eeadd70ee8000000004cdc47b932a67daf28c91a7bde6e]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g14a6ok : g14a6.all (cellCertified ma14 mb14) = true := by decide +kernel
def stage14 : Stage := ⟨0xffffe3800000000000007fffff8000000180000001ffffff,0xffffe3fe00000000000001ffffff800000060003f1ffffff,ma14,mb14,g14a0 ++ g14a1 ++ g14a2 ++ g14a3 ++ g14a4 ++ g14a5 ++ g14a6⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage14_ok : stageCertified stage14=true := by
  simp only [stageCertified,stage14,List.all_append,Bool.true_and,g14a0ok,g14a1ok,g14a2ok,g14a3ok,g14a4ok,g14a5ok,g14a6ok]
def ma15 : ℕ := 0xffffef8000000380000001fffffe000000000000038fffffffffe380000000000000ffffff0000000380000003efffff
def mb15 : ℕ := 0xffffef8f800000000003ffffff80000000000000ef8fffffffffe3ee00000000000003ffffff800000000003e3efffff
private def w015 : ℕ := 0x1fdc9d8c3f0067c1e55804bcbf9b3fe288cb45ff5333d8f0000000007febbb9dcc009fe926dff7f8b36d0195b43297fc1041afc000000002008077900ff761a0708000000003fe6ae5f7dfffc7e57f01be3c0f1
private def g15a0 := [mk false 18 5 0x206d31906700e0e24a87f8bdcb373f80c53b26013a15fe900000000081037d7f93fe0658b85ff9f4ab6cf1cd5fd8d80832c69f4011f4f14e00548b6dafe818926980000000040cc3cc1da009679680f786f68b6,
  mk false 24 33 0xd5fa0e00117e9eb77282122d52cc7119d90d20068ca1a90000000009832a26683ec4d6d1e4d5fa0e0006afd070008c921479f415cdeda2e3f5fa011afe36d402c8000000004be4e45dddef04d595c6afd07000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g15a0ok : g15a0.all (cellCertified ma15 mb15) = true := by decide +kernel
private def g15a1 := [mk false 88 6 0x20762113acffdc3db497f8a813b5bfb9af699603354aa4b0000000007fdc18472400188167202ac353d2fccf544df7fe6d682f403c990ee20156c84d0fe34cfaed800000000400bf47d2e0128d9742ff710d1ce,
  mk false 107 7 0x2079b909f10011266717f8ab5ee53fcbc53e5e035cd5447003fd59998000000003fcbce120a01a3ad182fc59562858003523e0c03a00d3de01e1e9ec0fe5efda458000000004011daa346007fd572cfededdaad]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g15a1ok : g15a1.all (cellCertified ma15 mb15) = true := by decide +kernel
private def g15a2 := [mk false 173 14 0xd5fa0e000ef7cc97f991c28de574c16a5ea19e41d2ee37084066a45aeb53a339e540be4000d5fa0e0006afd07000782e30c2dc95585285664b9ff6c0eeaece3b38486328da5808c8528b2a05f20006afd07000,
  mk false 174 13 0xd5fa0e000efdcfbf54921b886d24cb204c125e53899abb07b123e08ae03d1ac8e540be4000d5fa0e0006afd07000786552de0c97b25c3ba6997dae4eef5fd5a0384431abbf57b2b016f72a05f20006afd07000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g15a2ok : g15a2.all (cellCertified ma15 mb15) = true := by decide +kernel
private def g15a3 := [mk true 18 4 0x32a05f20011a821b6737c2c76fad3d70ca4b5df9472bdbf0000000008633e41efb126e870366d37625cb9502f90008cfd4de67be7598f561f26db32b4fb22e806780000000042405ad38585c6e45e53982b9391,
  mk true 24 34 0x1c555eec6f5615ff0298ef6ca3f25a9c4f4a05e2c23144b0000000008e7111db01abf41c000d5fa0e000dd7199709ab048884d47e42f9ffad8a44bdc0ee7d17ca480000000047057e2554d5fa0e0006afd07000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g15a3ok : g15a3.all (cellCertified ma15 mb15) = true := by decide +kernel
private def g15a4 := [mk true 29 24 0x1d3d1f238931062973c88c3fce024ff04986bde47cdde792273bf7b2a3782ca8a1abf41c000d5fa0e000e4660d0ce990e8713b44bcc37a22860bf12d4f000ed3859081cc17dd123f097b0d5fa0e0006afd07000,
  mk true 161 8 0x32a05f20006afd07000757a8a919a9a279d90253d27576d4dd941e28ca817c80052bf0500d18166efd1f9502f9000357e838003af7778381508ec983d27ebba8e6a71d9c798e540be4002925a99fe0c18a48185]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g15a4ok : g15a4.all (cellCertified ma15 mb15) = true := by decide +kernel
private def g15a5 := [mk true 162 7 0x32a05f20006afd07000743ab2a46a99a8df2be5b05106ef4c5c87b51ca817c80053e26e31197ec1def879502f9000357e838003a55941945504ad2b572b8f4468da65de9c146540be40029b80ff490c033cb330,
  mk true 165 86 0x32a05f2000c05b01565715bca9239abf41c00207011198b9502f9000b916e2f6aad3efe721b2a05f20019502f90005f663b3aa38599a661cd5fa0e001041e3feedca817c8005cc1a12d116d85dbf6d9502f9000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g15a5ok : g15a5.all (cellCertified ma15 mb15) = true := by decide +kernel
private def g15a6 := [mk true 166 3 0x32a05f2000ef98c99587d2a20fdcbf75c5b44e1ca60e3dd0ae39555480000000037b62070d65d59b1f039502f900077c8cbe653eb3b190fdfe87147db0cc8475b385a09b9dc4000000001baa05539b2fabea1ce,
  mk true 167 1 w015]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g15a6ok : g15a6.all (cellCertified ma15 mb15) = true := by decide +kernel
private def g15a7 := [mk true 168 1 w015,
  mk true 173 4 0xd5fa0e00100000000098cf1354b47a70770959d9c42312ff831061f92469561c561f5ac4c56eab542f06afd070007fb8766794bf99c662e416fe83ccd0e4f021780000000049cbc6dab6b0984422eb306d33f3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g15a7ok : g15a7.all (cellCertified ma15 mb15) = true := by decide +kernel
private def g15a8 := [mk true 174 4 0xd5fa0e0010000000009a4259430c806eadd3997562488eff71ea4c292067d32f56d07014f1747d0bdfe6afd070007fbfb9cdacca502d9a644b825bfece251fae780000000049beecc11ab5c3e1792b547c7e70]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g15a8ok : g15a8.all (cellCertified ma15 mb15) = true := by decide +kernel
def stage15 : Stage := ⟨0xffffe1800000000000006fffff0000000180000001e7ffff,0xffffe1e600000000000001ffffff800000000001e1e7ffff,ma15,mb15,g15a0 ++ g15a1 ++ g15a2 ++ g15a3 ++ g15a4 ++ g15a5 ++ g15a6 ++ g15a7 ++ g15a8⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage15_ok : stageCertified stage15=true := by
  simp only [stageCertified,stage15,List.all_append,Bool.true_and,g15a0ok,g15a1ok,g15a2ok,g15a3ok,g15a4ok,g15a5ok,g15a6ok,g15a7ok,g15a8ok]
def ma16 : ℕ := 0xffffcf0000000380000000ffffee0000000000000383ffffffff8380000000000000effffe0000000380000001e7ffff
def mb16 : ℕ := 0xffffcf07800000000003ffffff800000000000000003ffffffff800000000000000003ffffff800000000003c1e7ffff
private def w016 : ℕ := 0x2075fe7364ff8a17d837f8c2a2a7bfa097c14602f378d850000000007fdd5e8e1402a48fec603704402afc283c2cb7fd66424d403a678b0e01057bffafe35dc1c6800000000401391f7e201f3b1df0ff2d70c73
private def w116 : ℕ := 0x20743ce90f0003f5c847f8b7a066bfc6c9d29a034d2589d0000000007fdd0da9a3fee347d3a02315e464fc4105ce98008220dbc03a65741e01f920b02fe6022a1e800000000401325c2fe00623a1b8fec3d5432
private def g16a0 := [mk false 17 5 0x206deea04d00e101be27f8c28aa53f7a5e51ee0114e4adb000000000811010cc6bfe46fac8dffa5d761ef21e2185c807b84dccc013042bc20056ba032fe80ddbf380000000040c4f1f3d600a815242f7ca3d688,
  mk false 23 33 0xd5fa0e00117e401d1e820ddb9ab46f61c0e3dfff178e43000000000986d2da323ee11c97e8d5fa0e0006afd070008c8cd20d241597d0d6e3e7586150fe007d6b88000000004c02fb50c9effb75eb46afd07000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g16a0ok : g16a0.all (cellCertified ma16 mb16) = true := by decide +kernel
private def g16a1 := [mk false 55 1630 0x32a05f20006afd07000ca817c80049a1a6b369e9cd56ba86afd0700077e29e2941abf41c000d5fa0e0019502f9000357e838006540be4002524704c5ef4077cfc4357e838003bf58ddde0d5fa0e0006afd07000,
  mk false 56 1594 0x32a05f20006afd07000ca817c80049c5575bc9e8ca80ba66afd0700076e9adc431abf41c000d5fa0e0019502f9000357e838006540be4002535b94b96f386873f0357e838003b7960191cd5fa0e0006afd07000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g16a1ok : g16a1.all (cellCertified ma16 mb16) = true := by decide +kernel
private def g16a2 := [mk false 109 7 0x20735f870f002a010227f899fc3dbfd24499ba0370b21550000000007fdd443d53fd9e78efa01c050e94fc366764c7ff7b0b32c0387556f601925125efe592b02280000000040135b7f6a00da2e606fee9be3d4,
  mk false 110 7 0x20731aab810032fc1d07f8942cfa3fd4f41e760378b0f1f0000000007fdd543a23fd524433e01a5b8d76fc2d76fa37ff797877c038409f7a018f2f2cafe59a34718000000004013ec2b7e00de825dafee46ac58]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g16a2ok : g16a2.all (cellCertified ma16 mb16) = true := by decide +kernel
private def g16a3 := [mk false 175 13 0xd5fa0e000f0250cbb492afd4ba14d64d54ac1e580c9397072ef5632ad4bef49ee540be4000d5fa0e0006afd070007891d8949c9b8ac35ee6f12aed8aefbeaf01884025be565757990c232a05f20006afd07000,
  mk false 176 12 0xd5fa0e000f0661964693211641e4e0a979ac1e666d9923065a5c6cfac64954b5e540be4000d5fa0e0006afd070007801373e349943f80f26c17d4696f04c78ea4823513a6c54f8e4e1df2a05f20007332245ca]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g16a3ok : g16a3.all (cellCertified ma16 mb16) = true := by decide +kernel
private def g16a4 := [mk true 17 4 0x32a05f20011a915e7cf7c0c72dbdbcde61bf91f6ef1143f000000000877592b4431856ef2f66c455082b9502f90008d05d180cbe646b5de9ee0bf613afa0f0539b80000000042dbc2357588947e2813902d4228,
  mk true 23 34 0x1c7239028756a6b3d268f00e47aeda63de3be5e0ff62b5b0000000008f1d6d2029abf41c000d5fa0e000de530c394ab4b54d7b47e9418cbed6f01171eeda24f2e28000000004759209068d5fa0e0006afd07000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g16a4ok : g16a4.all (cellCertified ma16 mb16) = true := by decide +kernel
private def g16a5 := [mk true 30 25 0x1bb67e27854cf8bcda08869afd94d9941b05da014d5715d0000000008d5678b419abf41c000d5fa0e000d8bcde301a67107681c49140b416d000655defdd2fb82b80000000046889d6e4cd5fa0e0006afd07000,
  mk true 79 2 0x207439613effb07bd2e7f86ca8053fa81a175a031c828f30000000007fd8f629e4012ae57ba0328fcaaafc53f6f95801dbb974c0381f68b60267980fcfe8100f36800000000401206ade9ffa58d282fe9487663]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g16a5ok : g16a5.all (cellCertified ma16 mb16) = true := by decide +kernel
private def g16a6 := [mk true 80 2 0x20742f591affb44342a7f86fbf033fa98bc996031f41b490000000007fd943557c0112f1546031cf0b94fc534018e801bf1af540381dca6a025d0927cfe7f0d2558000000004011f5ab5dffb2c58e8fe9932812,
  mk true 81 2 0x2074229b9cffb7fea277f872c0f83faaf7d29e0321ef8770000000007fd98fabe400fb4b0860310fadaefc4e06c598019dadb8c037e4b466024b6dde6fe7be2be48000000004011aa440dffbcaf114fe9d442c0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g16a6ok : g16a6.all (cellCertified ma16 mb16) = true := by decide +kernel
private def g16a7 := [mk true 82 2 w016,
  mk true 83 2 w016]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g16a7ok : g16a7.all (cellCertified ma16 mb16) = true := by decide +kernel
private def g16a8 := [mk true 103 1 w116,
  mk true 104 1 w116]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g16a8ok : g16a8.all (cellCertified ma16 mb16) = true := by decide +kernel
private def g16a9 := [mk true 175 4 0xd5fa0e001000000000988737ee2c8d5878395a4941f072ffeb3f64894d673cb9d75a2493ed5f2e75c6c6afd070007f8d565e24beaf04bda49e13a5e8d3c67f59d8000000004ae3310f12bd322bfdcacd4575fa,
  mk true 176 4 0xd5fa0e0010000000009a1d952c6c94fb135d19e108cd12ffd885ac994b1858ced833d3b99964c608e9c6afd070007f952b7d34ca75cf75a4e0557904d0ed8c9258000000004ae59dcb36c39f8ef46aeeb5c4e5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g16a9ok : g16a9.all (cellCertified ma16 mb16) = true := by decide +kernel
def stage16 : Stage := ⟨0xffff818000000000000067fffe0000000180000000e3ffff,0xffff800000000000000001ffffff800000000001c0e3ffff,ma16,mb16,g16a0 ++ g16a1 ++ g16a2 ++ g16a3 ++ g16a4 ++ g16a5 ++ g16a6 ++ g16a7 ++ g16a8 ++ g16a9⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage16_ok : stageCertified stage16=true := by
  simp only [stageCertified,stage16,List.all_append,Bool.true_and,g16a0ok,g16a1ok,g16a2ok,g16a3ok,g16a4ok,g16a5ok,g16a6ok,g16a7ok,g16a8ok,g16a9ok]
def ma17 : ℕ := 0xffff8e0000000000000000ffffe00000000000000380fffffffe03800000000000000ffffe0000000000000000e3ffff
def mb17 : ℕ := 0xffff8e038000000000001ffffe000000000000000000fffffffe000000000000000000fffff000000000000380e3ffff
private def w017 : ℕ := 0x206f73643700e1340ef7f8cc39e4bf6b39cec200bdfa39d000000000812dd5de3bfee11d64dffb37ce76f24e6f8f68078f9196c014d21506007113a30fe7e130e480000000040c1fd726200b4217a6f7e1b8003
private def w117 : ℕ := 0x2077b95acaffd27464e7f8a80f413fb67ad8ba032d41e330000000007fd98b3c8c004b4712202d8d328afc42bb7bc7fcee53c0c03a21af4a00d484a46fe2e7abe38000000004012c5e68a02222da8cff52c8ef5
private def w217 : ℕ := 0x23bec28c856557755cb81d10063942a9692831a19928c7f1177e2cdaca817c8001abf41c000d5fa0e001192d47614b1679375cc160ac847617c49d94acdef364ba89c45e8f4e540be4000d5fa0e0006afd07000
private def w317 : ℕ := 0x2076acf348ff8c4817e7f8bdcc4e3fa0652e3a02f0392630000000007fdb6002a4027cab7a6037b141b4fc4122d497fdb18fe2c03a81f2e601174fa22fe382cb178000000004012e948ca01c5783c4ff32effb9
private def g17a0 := [mk false 15 5 w017,
  mk false 16 5 w017]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g17a0ok : g17a0.all (cellCertified ma17 mb17) = true := by decide +kernel
private def g17a1 := [mk false 21 5 w017,
  mk false 22 5 w017]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g17a1ok : g17a1.all (cellCertified ma17 mb17) = true := by decide +kernel
private def g17a2 := [mk false 89 6 w117,
  mk false 90 6 w117]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g17a2ok : g17a2.all (cellCertified ma17 mb17) = true := by decide +kernel
private def g17a3 := [mk false 91 6 0x2076de1795001d4994d7f8c1260bbfcf8d33d20360664870000000007fdac05ab3fdfd5039e02052de66fc471ec867fe721d9c403ab74dc2015670306fe41d98548000000004012d3b0aa016706e6aff182128c,
  mk false 92 6 0x207628bac3001f6442a7f8bee3c43fd01cc04603622765d0000000007fdb78784bfdf38859201f8ad1e4fc47f50b77fe90db6ec03ab84cd2016020db2fe437e5938000000004012cc1d860157b42daff13e94e0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g17a3ok : g17a3.all (cellCertified ma17 mb17) = true := by decide +kernel
private def g17a4 := [mk false 106 7 0x20759574d1000fd2c077f8ac17683fca6dbaf20358f32910000000007fdaed8db3fe65bf37a021e0269efc45970b4800353d3c403a586f6201e33207efe5d40dd98000000004013642922008820056fecf6f7d7,
  mk false 167 244 0x32a05f20006afd0700066af0ce141abf41c0025723afbf343d0ef7e1ca817c800583be81a858d34c89799502f9000357e838003304f615a0d5fa0e0012ba1dc5b3a2465e780e540be4002bf4b718b2c8a8b5a02]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g17a4ok : g17a4.all (cellCertified ma17 mb17) = true := by decide +kernel
private def g17a5 := [mk false 168 241 0x32a05f20006afd0700065629c6789abf41c0025ebc8a2b14279206e2ca817c800588d27ead186da4abef9502f9000357e83800325c84bf0cd5fa0e0012f7b3f78ea19815728e540be4002c1e3a3f34c5721d7f3,
  mk true 15 3 0x32a05f20011acd942ce7c5553129bbe6127c59ef983c8890000000008968711bbb21f5783826d49f51dd9502f90008d29ef118be68e36aa5e569e7110f6da7b4528000000004408de20918dd5a563338b47c961]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g17a5ok : g17a5.all (cellCertified ma17 mb17) = true := by decide +kernel
private def g17a6 := [mk true 16 4 0x32a05f20011acb1d7247c1bb8f11bc5e4efdc9f384745ed000000000889d38debb1cd78931a6bef626c39502f90008d24bb88f3e6c028365ea5c09040f873684d980000000043668b52598a9491c1738d4ba16a,
  mk true 21 117 w217]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g17a6ok : g17a6.all (cellCertified ma17 mb17) = true := by decide +kernel
private def g17a7 := [mk true 22 117 w217,
  mk true 31 117 w217]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g17a7ok : g17a7.all (cellCertified ma17 mb17) = true := by decide +kernel
private def g17a8 := [mk true 32 117 w217,
  mk true 84 2 w317]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g17a8ok : g17a8.all (cellCertified ma17 mb17) = true := by decide +kernel
private def g17a9 := [mk true 85 2 w317,
  mk true 86 2 w317]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g17a9ok : g17a9.all (cellCertified ma17 mb17) = true := by decide +kernel
private def g17a10 := [mk true 102 1 0x2075cf7c02fffe6a3577f8b42f6b3fc4f91bc2034a65a950000000007fdaf9dbbbfefa22036025135c00fc462b4ec800980f4f403a63829e020319db8fe620244380000000040131392fa005563fb4fec16942c]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g17a10ok : g17a10.all (cellCertified ma17 mb17) = true := by decide +kernel
def stage17 : Stage := ⟨0xfffe018000000000000007fffe000000000000000061ffff,0xfffe0000000000000000007ffff00000000000018061ffff,ma17,mb17,g17a0 ++ g17a1 ++ g17a2 ++ g17a3 ++ g17a4 ++ g17a5 ++ g17a6 ++ g17a7 ++ g17a8 ++ g17a9 ++ g17a10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage17_ok : stageCertified stage17=true := by
  simp only [stageCertified,stage17,List.all_append,Bool.true_and,g17a0ok,g17a1ok,g17a2ok,g17a3ok,g17a4ok,g17a5ok,g17a6ok,g17a7ok,g17a8ok,g17a9ok,g17a10ok]
def ma18 : ℕ := 0xfffe0000000000000000000fffc00000000000000000fffffffe000000000000000007ffe0000000000000000000ffff
def mb18 : ℕ := 0xfffe000000000000000003fffc000000000000000000fffffffe0000000000000000007fff800000000000000000ffff
private def w018 : ℕ := 0x32a05f20019502f90007154f26c4275f66f1dd6ba80d5c2becf0bd01ca817c8002faad86d59eedfde1339502f9000ca817c80038ebfa304d3ddb8ab84b39fb77875fe1b38fa6540be400176f65c40cf88ae1f52
private def w118 : ℕ := 0x20757bebd5001ef5b9e7f8c6d2913fd026f77a0360eb9a50000000007fdc731f93fdf6152a201eee2198fc430bf307fe9200fbc03a557eea015d24dc8fe451018c8000000004012e6224e015790ab6ff119e306
private def w218 : ℕ := 0x20766e8db8ff92622827f8c922e03fa2ddd4c202f23d3bd0000000007fdbf210cc0259f59ae0366f7d50fc3c88a127fe0e7d00c03a3ab94e0132a0998fe3e97872800000000401314ffc2019b1967eff22f5bd4
private def g18a0 := [mk false 10 22 0xfe77675cd9502f9000748110b8e2d47e5d225720215140aa199ed3eca817c8004111434968d5fa0e0007d36c74b0ca817c8003a82a1a7216d9369668b6eedb6ef557cb8fcae540be400202ca98f706afd07000,
  mk false 11 24 0x110c669e579502f900073b6821a42dfa8686157c0c1b146aeb46e40eca817c8003de3ec73a8d5fa0e000865affd0fca817c8003a1de00ab1732917f56bbefe674f57c95b4006540be4001e969a56506afd07000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g18a0ok : g18a0.all (cellCertified ma18 mb18) = true := by decide +kernel
private def g18a1 := [mk false 12 27 w018,
  mk false 13 27 w018]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g18a1ok : g18a1.all (cellCertified ma18 mb18) = true := by decide +kernel
private def g18a2 := [mk false 14 27 w018,
  mk false 93 6 w118]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g18a2ok : g18a2.all (cellCertified ma18 mb18) = true := by decide +kernel
private def g18a3 := [mk false 94 6 w118,
  mk false 105 7 0x2074b4244f0043464367f8a68f7abfdafa13fe03854c29d0000000007fdc0d2913fcbdb345e018759812fc439cd488003e9835403a2c023601e3b808cfe5d6e89b800000000401347ff6e0080ee936fecd53bcc]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g18a3ok : g18a3.all (cellCertified ma18 mb18) = true := by decide +kernel
private def g18a4 := [mk false 177 70 0x1ecae7fc60ff358f4404edcb6384c21fd6ffe32a05f2001342cfb728ca817c8006540be40011f558ade6f7524b2637f1fa3930274fd9eaae135f6438d9502f900099d7cca0de540be40032a05f20008f3852f75,
  mk false 178 65 0x1e5bec858b01bdd372d4f7c46be44339bc0e4f2a05f2001335e77401ca817c8006540be400118af095f4f3b1271e3805f77b92a7a20cf3ee1c4b517879502f900099650cd0f6540be40032a05f20008b95f0ba5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g18a4ok : g18a4.all (cellCertified ma18 mb18) = true := by decide +kernel
private def g18a5 := [mk false 179 19 0x109559267ef64197f059546df71552eaed32e5ef590afd707f40fd15aea10d679e540be4000d5fa0e0008016633207b50f414ccb00eea1969a47a21a2f4b5abbb583c10a35cd73c10146f2a05f20006afd07000,
  mk false 180 18 0x1145a99c6cf755ebd0b9607a109f53f8eece21efe9f809508429655faf3684e66e540be4000d5fa0e000859abae057bdb2107f4b6151848ea2b6ee060f4fe64f2283e873aefd78723bfd32a05f20006afd07000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g18a5ok : g18a5.all (cellCertified ma18 mb18) = true := by decide +kernel
private def g18a6 := [mk false 181 17 0x12076bb7a0f87ce8e1696cd70837551a6603c1f0b7f4ed30896648abafd846db4e540be4000d5fa0e0008baa7b22c7c6e6d94a4bc481e9ceabc2a2ffaf5646df3384124bd1c57d83262872a05f20006afd07000,
  mk false 182 16 0x12d96b8b12f9be59d9997a1dd28ad6538ad835f19d6526b08f145483b0878f4fa6540be4000d5fa0e000923cfadf77d0eda69d4c2f16aaeeb58c82cc0f5d603db1843fca175583012c3632a05f20006afd07000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g18a6ok : g18a6.all (cellCertified ma18 mb18) = true := by decide +kernel
private def g18a7 := [mk false 183 15 0x13be9dc86efb1e7462b98878c8a657a8784b05f29dcedab095506932b1470df9be540be4000d5fa0e0009968da1be7dbe8d9414ca258c9dec034905f0f654d4e968471a736558900189432a05f20006afd07000,
  mk false 184 14 0x14b9c2f5d4fca17d8719980f711c591d0f6cadf3bc74e6309c2ff9c7b21924f43e540be4000d5fa0e000a1441ea9d7e7fa50534d1f8847f2cbd9d2c66f6e2701ae84a88a38058f92d1ba72a05f20006afd07000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g18a7ok : g18a7.all (cellCertified ma18 mb18) = true := by decide +kernel
private def g18a8 := [mk true 10 32 0x32a05f20019502f900072f48db34254074fda55351df31ab5416208eca817c8003608657b6604a1e3a0f9502f9000ca817c80039bae341ed2ce155d40a77ad3d6f5b1b2f03c6540be4001a9dd2c23d0369c2381,
  mk true 11 36 0x32a05f20019502f9000721d9fc5fa657c7c0ad5fdb25350ba2dc3e31ca817c80032c04ad415f9697b6f39502f9000ca817c800394fd638d1359de509cadbccbfa55d91591276540be40018f9da6088fdce12e33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g18a8ok : g18a8.all (cellCertified ma18 mb18) = true := by decide +kernel
private def g18a9 := [mk true 12 40 0x32a05f20019502f900071538772727614ff5796bbb510a8bed52c52aca817c8002fa69a4555eec713bc39502f9000ca817c80038eb35c7b53dec14758b3aa2408f5fe5044abe540be400176d1a0a26f87d77e98,
  mk true 13 44 0x32a05f20019502f9000709540a22a85e5e0c257700d8ebec33dc1635ca817c8002cb7343c45e4acd1ff19502f9000ca817c800388c7fca2145d667eceb94a1820a621943ec7e540be40015f581d030f37103a6a]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g18a9ok : g18a9.all (cellCertified ma18 mb18) = true := by decide +kernel
private def g18a10 := [mk true 14 122 0x1cab0985ff9502f9000859cbec703cf7a92875565458598d6a2b6161ca817c8002b18623458d5fa0e000e415ad198ca817c800437387cac5edd2c0ca4a785406b26c49d3f966540be40014fa0c4ba26afd07000,
  mk true 87 2 w218]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g18a10ok : g18a10.all (cellCertified ma18 mb18) = true := by decide +kernel
private def g18a11 := [mk true 88 2 w218,
  mk true 101 1 0x207575f1f100059f0657f8bdab6e3fc7a63442034efbef10000000007fdbd55753fec13ff3602362a57efc4a41421800c695bcc03a23f92a02103f1aafe64effa9800000000401298dc4e00366dd74febc2bf47]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g18a11ok : g18a11.all (cellCertified ma18 mb18) = true := by decide +kernel
private def g18a12 := [mk true 177 109 0x32a05f2001108e0013e4b997e05db4d0053c72ffa8c0b037fcfbaf5dca817c8006540be40032a05f20019502f900087ec07a0925fc2a21dda9e817c4f7e5b6ca9ebfc9269586540be40032a05f20019502f9000,
  mk true 178 102 0x32a05f200114a4fb7dc4897515f8b55a432fdb0ef25e0237fbb31b7fca817c8006540be40032a05f20019502f900089f7486a9a4808b7709ae4f2375385eafcd96bfbf119d86540be40032a05f20019502f9000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g18a12ok : g18a12.all (cellCertified ma18 mb18) = true := by decide +kernel
private def g18a13 := [mk true 179 8 0xd5fa0e0010000000009b2e8dbddceb3af3811b3fad3f36ffc654dce9ec7e133d5f533d833926f4fc5da6afd070007fa0b254d4d4cb59a4a79f565534db7995ae88000000004ff6a6aaeefd190545e9024c432c,
  mk true 180 7 0xd5fa0e001000000000994730086503241903dc6d2b792cfff0cbda7a319faf57e119862d11073e498566afd070007fd215cd5d17b45d07a81f8d2428c5fc3fc488000000004e15aa733b09a234296a6b7cf766]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g18a13ok : g18a13.all (cellCertified ma18 mb18) = true := by decide +kernel
private def g18a14 := [mk true 181 7 0xd5fa0e001000000000a1eb659cf5149898ef59b0d6f1a2ff99661dd9f5d56461e35c4f1f9d35e08cb966afd070007fc3129ad51a75b228a8ece61f98c94cb9c5f8000000004f99747a8f1c234bf349e1ec05f9,
  mk true 182 7 0xd5fa0e00100d5aea07a2ac5fc90537d5245d1a1aa1f957008866415a34e1fcf06540be40011f11a66226afd07000804a6d20bd21f6930d2a139b7214cc3eca3ce809462df2d19c333f9f2a05f200092924aff4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g18a14ok : g18a14.all (cellCertified ma18 mb18) = true := by decide +kernel
private def g18a15 := [mk true 183 6 0xd5fa0e001048186e0ea3b71c5aed717326f4dab8b5f86d045358f15a9dc76f366540be4000f58983afa6afd070008227bd35c52bf8984eebe702c10ed0b1b371f82810207e54de92984f2a05f20007e27cef89,
  mk true 184 6 0xd5fa0e001092e28644a7d3d28c45b80743655a735ceed108ffbeb59afee66d656540be4000d5fa0e0006afd070008487fcd73d46fbc683ee2bf8ebd2d0f163cd784e646c05d8495f7b7f2a05f20006afd07000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g18a15ok : g18a15.all (cellCertified ma18 mb18) = true := by decide +kernel
def stage18 : Stage := ⟨0xfffe000000000000000003ffe00000000000000000007fff,0xfffe0000000000000000003fff8000000000000000007fff,ma18,mb18,g18a0 ++ g18a1 ++ g18a2 ++ g18a3 ++ g18a4 ++ g18a5 ++ g18a6 ++ g18a7 ++ g18a8 ++ g18a9 ++ g18a10 ++ g18a11 ++ g18a12 ++ g18a13 ++ g18a14 ++ g18a15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage18_ok : stageCertified stage18=true := by
  simp only [stageCertified,stage18,List.all_append,Bool.true_and,g18a0ok,g18a1ok,g18a2ok,g18a3ok,g18a4ok,g18a5ok,g18a6ok,g18a7ok,g18a8ok,g18a9ok,g18a10ok,g18a11ok,g18a12ok,g18a13ok,g18a14ok,g18a15ok]
def ma19 : ℕ := 0xffc000000000000000000003ff80000000000000000000fffe00000000000000000003ff8000000000000000000007ff
def mb19 : ℕ := 0xffc0000000000000000000fff800000000000000000000fffe000000000000000000003ffe00000000000000000007ff
private def w019 : ℕ := 0x32a05f20019502f900075cc2ae09a172f760612b100b4c2a429f8897ca817c800412e91a50e2c1f63f5d9502f9000ca817c8003b25f0ad210e6fc4632935cc55d0528f69e1c6540be4002031084d111729debea
private def w119 : ℕ := 0x207562e107001d2485d7f8c513cabfcf7454a60360297150000000007fdc609d23fdfee945201f21e030fc3fd17b17fec3f1bac03a34628e016b77d14fe483d1b180000000040133a50aa013f4f95eff0723226
private def w219 : ℕ := 0x32a05f20019502f900075cb93e0da17462d1052b1c61f82a42d332f2ca817c800412bdb52e22c0c11d359502f9000ca817c8003b25a06d990e7bd6c8293635408f52912133ce540be400202f974e21171f9a20f
private def w319 : ℕ := 0x2075a0799effef3b0927f8b33f743fbfe205be033e702a70000000007fdb571efbff698e2820272cf8cafc41b581f800abd2dfc03a2246ae020689ba4fe6325097800000000401336be0200455292efeb995bf6
private def g19a0 := [mk false 7 24 0x2c488fa4cf9502f900076f877eada1d6b2c3f523ab5238e9d29cf5a3ca817c8004684dfdbd6000000001604c61c6bca817c8003bbcac5f8d120b0728e8fcf971944f08501de6540be40022e401d159000000000,
  mk false 8 27 w019]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g19a0ok : g19a0.all (cellCertified ma19 mb19) = true := by decide +kernel
private def g19a1 := [mk false 9 27 w019,
  mk false 95 6 w119]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g19a1ok : g19a1.all (cellCertified ma19 mb19) = true := by decide +kernel
private def g19a2 := [mk false 96 6 w119,
  mk false 97 6 0x20754e49a3001a152197f8c0f4c83fce493e0a035e3ca830000000007fdc2fc21bfe1547ee201fa53ec2fc3a93d237ff5b4f97403a4fc2ea019b1a396fe4fa6c788000000004013abccee00f55330efeeb5b650]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g19a2ok : g19a2.all (cellCertified ma19 mb19) = true := by decide +kernel
private def g19a3 := [mk false 104 7 0x2074bd5e310004a090b7f8b2559f3fc6d4d0ea034e3a0990000000007fdc18c653febb13166022d35d98fc43b41358001ecdbd403a6db64e01db44d64fe5b06d2080000000040135f4dc6008c6477afed05f54e,
  mk false 185 17 0x16fcd91f3f004bb0e7f9b4db0754dc499cc61df7507807f0aea84176b3f7441d86540be4000d5fa0e000b35b9cecb805145c044e093eb53ae53ea6bdcf89b8bb9485391138b59e627418b2a05f20006afd07000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g19a3ok : g19a3.all (cellCertified ma19 mb19) = true := by decide +kernel
private def g19a4 := [mk false 186 15 0x18210ae7d50212d9dc19c6e5063a5dfb8daa71f8ac101010b70e1a71b4f313ca96540be4000d5fa0e000bc58bc00a813a78d464ea5ab1dc2f30a7c0e4f913e4602857f413f7da656a393f2a05f20006afd07000,
  mk false 187 14 0x195eba2a59041722fde9dc2c6689dfe1b5196df9c790efd0c0e46f33b60cb5846e540be4000d5fa0e000c64c38eb1823bf5f134f51dd31770245bf8daf99a9a8e185cde1bfddaf27ea50f2a05f20006afd07000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g19a4ok : g19a4.all (cellCertified ma19 mb19) = true := by decide +kernel
private def g19a5 := [mk false 188 12 0x1ac1c4266f065037cd99f32f0821e1fa41feadfb2b1b5510cbcb558eb74582466e540be4000d5fa0e000d16a8bec583577ea32d00ce5694b1317d3532fa412ad848624a66b25b8eecd0f32a05f20006afd07000,
  mk true 7 36 0x32a05f20019502f900076c54e4de203dc84ff11cbee3aa29e96c98a2ca817c80044eaf24fe2389fe87d39502f9000ca817c8003ba217e8d504c4f9c868c371b12d4fc5ea5206540be400220f1004d31d6907878]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g19a5ok : g19a5.all (cellCertified ma19 mb19) = true := by decide +kernel
private def g19a6 := [mk true 8 40 w219,
  mk true 9 40 w219]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g19a6ok : g19a6.all (cellCertified ma19 mb19) = true := by decide +kernel
private def g19a7 := [mk true 89 2 0x2076607540ff967a9017f8cbc8b23fa44a90e602f43f01f0000000007fdbfe023c023ce2a46035be7d8efc3fd278a7fe8a0c42403a02b98a015921184fe4636a2c8000000004012f3979e015ad0db8ff1149526,
  mk true 90 2 0x20764c14baff9a118697f8caa805bfa56a53a602f781d8f0000000007fdbf74184021f872220352254d8fc40e2ee57fea38413c03a0da3ba01615d230fe47543a08000000004012ea14be014db2648ff0dd99fa]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g19a7ok : g19a7.all (cellCertified ma19 mb19) = true := by decide +kernel
private def g19a8 := [mk true 99 1 w319,
  mk true 100 1 w319]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g19a8ok : g19a8.all (cellCertified ma19 mb19) = true := by decide +kernel
private def g19a9 := [mk true 185 9 0xe644eb4bd13baabd0ac11176dbe6540be40013f9afd59913051b19cb15535cd46540be4001073de45347683835ec892c2ecfb5e84fd72e72a05f2000aa14c4dd2894fadfa7d9a21e5b332a05f20007aa942ec0,
  mk true 186 7 0x1107b49be712c5ecc0dc1a41e8ab6540be40013d28290c5121149f0dae3b90e8c6540be40012b861643c8b95c670688ad096a5de617f475f2a05f2000ab5355e6088d212d32585ef3ff972a05f200089e4ef68d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g19a9ok : g19a9.all (cellCertified ma19 mb19) = true := by decide +kernel
private def g19a10 := [mk true 187 5 0x13d66ee27711480b48cb828a60796540be400175281017710b1479f2b1b51e385e540be40010db931edea1a17f737880775b25db9cd424632a05f2000bbdc271548835b64d558cfa6bc1b2a05f20008805ecaf8,
  mk true 188 4 0x16ba550a9d0f9370055aab38f7726540be4001c4461d1890f211b056b7c16b61be540be4000d5fa0e000b8a54fa87872f8ec85d50b18dd332a05f2000e27dde56b876f962fa5bbc40d1bf2a05f20006d24535f2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g19a10ok : g19a10.all (cellCertified ma19 mb19) = true := by decide +kernel
def stage19 : Stage := ⟨0xfe00000000000000000001ff8000000000000000000003ff,0xfe000000000000000000001ffe00000000000000000003ff,ma19,mb19,g19a0 ++ g19a1 ++ g19a2 ++ g19a3 ++ g19a4 ++ g19a5 ++ g19a6 ++ g19a7 ++ g19a8 ++ g19a9 ++ g19a10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage19_ok : stageCertified stage19=true := by
  simp only [stageCertified,stage19,List.all_append,Bool.true_and,g19a0ok,g19a1ok,g19a2ok,g19a3ok,g19a4ok,g19a5ok,g19a6ok,g19a7ok,g19a8ok,g19a9ok,g19a10ok]
def ma20 : ℕ := 0xfe00000000000000000000007f000000000000000000000fe000000000000000000001fc0000000000000000000000ff
def mb20 : ℕ := 0xfe000000000000000000003fe0000000000000000000000fe0000000000000000000000ff800000000000000000000ff
private def w020 : ℕ := 0xd5fa0e000ba972d3fc7501eedfb9abf41c0019c0d02f7138e7adae8ca817c8006540be400144bc87ad86afd070005cd533f0f3adb145974d5fa0e000ca9ed18ef9cca3900c6540be40032a05f2000a54a5e93e
private def w120 : ℕ := 0x32a05f20019502f90007a623dfe81bc50da55ce88c060448a13931b8ca817c80052a91526e667b369f3d9502f9000ca817c8003d70478c48e0fd3f01c721f01816458518fe96540be40028ed99580134f3f17b6
private def w220 : ℕ := 0xd5fa0e001000000000800000000400000000201f4b27d4ffbf3dc16938763e484aaa634dd925c71baa26afd070007fa889780c00000000202044bdbd00000000080000000049d90fdb7a5462db6b693416e5d0
private def g20a0 := [mk false 2 10 0x178b35f0dd9502f90007d12894cc205dd2bd80eb60a0f2679abdb869ca817c80060672dff718cfa3a82ca712923d4ca817c8003ec9ec9d790bc0335da757c5b0fc3d36b507be540be4003000407e38bb4a214be,
  mk false 3 14 0x13893da8239502f90007bf451000a2e51e560101e0d7d327fd456c7fca817c8005ca9b90879594beee8687668c424ca817c8003e3ccc0bd51fc279a908099c21f44041836cf6540be4002e276fae46a1c031c7d]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g20a0ok : g20a0.all (cellCertified ma20 mb20) = true := by decide +kernel
private def g20a1 := [mk false 4 17 0xfe4afa55b9502f90007af27938225312fde6d1645b8e4c855d11142ca817c800595009006d2a58f47d46afd07000ca817c8003dbd9f31e931d66d5b28aa48efec42fe1b713e540be4002c7ed2f4828ac3a5069,
  mk false 5 21 0xd5fa0e0019502f90007a0652d04271277030127c9de9668a786645aca817c8005623cf0fcd06d91b3826afd07000ca817c8003d42b4e5dd3b6a519a691bb6719045b784b47e540be4002aab0c3a5484877eab7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g20a1ok : g20a1.all (cellCertified ma20 mb20) = true := by decide +kernel
private def g20a2 := [mk false 6 25 0x32a05f20019502f90007835400e39e7061123908784744a9686a8839ca817c8004a49fe895a4c04a41219502f9000ca817c8003c5a8be7e0f65c2bd7a82106987a4bbecc349e540be40024be1fa289271d73b0c,
  mk false 98 586 0xd5fa0e0013623068a47f923f2c01abf41c000d5fa0e0006afd07000357e838001abf41c00170abd48c06afd070009ab9844463f9c422a34d5fa0e0006afd07000357e838001abf41c000d5fa0e000b8a7703a2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g20a2ok : g20a2.all (cellCertified ma20 mb20) = true := by decide +kernel
private def g20a3 := [mk false 99 589 0xd5fa0e001357cd56977fca003f41abf41c000d5fa0e0006afd07000357e838001abf41c0016f7cafcf26afd070009a66813aebfb81ca458d5fa0e0006afd07000357e838001abf41c000d5fa0e000b80fe7b8b,
  mk false 100 592 0xd5fa0e00134d6562cb80026dd809abf41c000d5fa0e0006afd07000357e838001abf41c0016e5f571126afd070009a1355f513fd44ca9e0d5fa0e0006afd07000357e838001abf41c000d5fa0e000b7814b2b5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g20a3ok : g20a3.all (cellCertified ma20 mb20) = true := by decide +kernel
private def g20a4 := [mk false 101 595 0xd5fa0e001342f695f6803bb3ede9abf41c000d5fa0e0006afd07000357e838001abf41c0016d56ed0786afd0700099bff31dcbff0e6b5acd5fa0e0006afd07000357e838001abf41c000d5fa0e000b6fd0da56,
  mk false 102 597 0xd5fa0e0013387d94e2807640a2f9abf41c000d5fa0e0006afd07000357e838001abf41c0016c6b978ae6afd07000996c3d0f6400e24ffc8d5fa0e0006afd07000357e838001abf41c000d5fa0e000b68781bdd]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g20a4ok : g20a4.all (cellCertified ma20 mb20) = true := by decide +kernel
private def g20a5 := [mk false 103 599 0xd5fa0e00132dfb4ecf80b17fbb19abf41c000d5fa0e0006afd07000357e838001abf41c0016b9134a6e6afd0700099183ba9e402bbbc5f8d5fa0e0006afd07000357e838001abf41c000d5fa0e000b61a75201,
  mk false 189 58 w020]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g20a5ok : g20a5.all (cellCertified ma20 mb20) = true := by decide +kernel
private def g20a6 := [mk false 190 58 w020,
  mk false 191 58 w020]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g20a6ok : g20a6.all (cellCertified ma20 mb20) = true := by decide +kernel
private def g20a7 := [mk true 2 13 0x2bbaed96c99502f90007e4dc18449dae851d40d5fa0e0007d29f487bc44151162da53c8c0a64d952f7296732d2d49ca817c8003f8851edf4f9300fa6a6afd070003f335f679609fdbf5aac24bfff132e0a4aa22,
  mk true 3 20 0x317ce961539502f90007d7b0ce3c9c36b3b3e4d5fa0e000861a10fb2c720bde86d4d845c5e27422b3fc7947afdb19ca817c8003f1e1ca5f8ed7259afc6afd070004398aa336e211a6825a974a686e540ebfa7be]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g20a7ok : g20a7.all (cellCertified ma20 mb20) = true := by decide +kernel
private def g20a8 := [mk true 4 26 w120,
  mk true 5 26 w120]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g20a8ok : g20a8.all (cellCertified ma20 mb20) = true := by decide +kernel
private def g20a9 := [mk true 6 26 w120,
  mk true 91 2 0x20763f9538ff99df9fe7f8cda4a13fa5afca6a02f6a8ca10000000007fdc6ee8440229c19ba034f43e58fc3f110b47feb983764039d8352a016748482fe49b16de8000000004012ec5aa60140e8498ff090a294]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g20a9ok : g20a9.all (cellCertified ma20 mb20) = true := by decide +kernel
private def g20a10 := [mk true 92 2 0x20760cc69aff9ca80a17f8ca0999bfa65e58ea02f9086a50000000007fdc4e314c020fc5f560346c1dc2fc4319cd18000000004039c5e06201cfdfe66fe5b683aa8000000004012f33aea009970d96fed5335d5,
  mk true 98 409 0xd5fa0e00138abfe94a813a1affc9abf41c000d5fa0e0006afd070004f25a58db1abf41c000d5fa0e0006afd070009bff38c98c07111dbf4d5fa0e0006afd07000357e8380027a03d7888d5fa0e0006afd07000]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g20a10ok : g20a10.all (cellCertified ma20 mb20) = true := by decide +kernel
private def g20a11 := [mk true 189 13 w220,
  mk true 190 13 w220]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g20a11ok : g20a11.all (cellCertified ma20 mb20) = true := by decide +kernel
private def g20a12 := [mk true 191 13 w220]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g20a12ok : g20a12.all (cellCertified ma20 mb20) = true := by decide +kernel
def stage20 : Stage := ⟨0xe000000000000000000000fc00000000000000000000007f,0xe00000000000000000000007f8000000000000000000007f,ma20,mb20,g20a0 ++ g20a1 ++ g20a2 ++ g20a3 ++ g20a4 ++ g20a5 ++ g20a6 ++ g20a7 ++ g20a8 ++ g20a9 ++ g20a10 ++ g20a11 ++ g20a12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage20_ok : stageCertified stage20=true := by
  simp only [stageCertified,stage20,List.all_append,Bool.true_and,g20a0ok,g20a1ok,g20a2ok,g20a3ok,g20a4ok,g20a5ok,g20a6ok,g20a7ok,g20a8ok,g20a9ok,g20a10ok,g20a11ok,g20a12ok]
def ma21 : ℕ := 0xc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007
def mb21 : ℕ := 0xc0000000000000000000000fc00000000000000000000000000000000000000000000007e00000000000000000000007
private def w021 : ℕ := 0x32a05f20006afd07000ca817c8001abf41c0017f05ec68c6afd070006b37107d01abf41c000d5fa0e0019502f9000357e838006540be4000d5fa0e000bdcc90df8357e8380036004eb53cd5fa0e0006afd07000
private def w121 : ℕ := 0x32a05f20006afd07000ca817c8001abf41c002d6c8a927e6afd07000ca817c8001abf41c000d5fa0e0019502f9000357e838006540be4000d5fa0e0016842636fb357e838006540be4000d5fa0e0006afd07000
private def w221 : ℕ := 0x32a05f20006afd07000ca817c800509b2da12cd5fa0e0019502f9000357e838001abf41c000d5fa0e0019502f9000357e838006540be40028c14c556a6afd07000ca817c8001abf41c000d5fa0e0006afd07000
private def g21a0 := [mk false 0 3414 w021,
  mk false 1 3414 w021]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g21a0ok : g21a0.all (cellCertified ma21 mb21) = true := by decide +kernel
private def g21a1 := [mk true 0 4432 w121,
  mk true 1 4432 w121]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def g21a1ok : g21a1.all (cellCertified ma21 mb21) = true := by decide +kernel
private def g21a2 := [mk true 93 3030 0x32a05f20006afd07000ca817c8005098c091bcd5fa0e0019502f9000357e838001abf41c000d5fa0e0019502f9000357e838006540be40028c01c195c6afd07000ca817c8001abf41c000d5fa0e0006afd07000,
  mk true 94 3027 w221]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g21a2ok : g21a2.all (cellCertified ma21 mb21) = true := by decide +kernel
private def g21a3 := [mk true 95 3027 w221,
  mk true 96 3027 w221]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g21a3ok : g21a3.all (cellCertified ma21 mb21) = true := by decide +kernel
private def g21a4 := [mk true 97 3027 w221]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem g21a4ok : g21a4.all (cellCertified ma21 mb21) = true := by decide +kernel
def stage21 : Stage := ⟨0x3,0x3e00000000000000000000003,ma21,mb21,g21a0 ++ g21a1 ++ g21a2 ++ g21a3 ++ g21a4⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem stage21_ok : stageCertified stage21=true := by
  simp only [stageCertified,stage21,List.all_append,Bool.true_and,g21a0ok,g21a1ok,g21a2ok,g21a3ok,g21a4ok]
end Sphere4D7Witness

namespace Sphere4D7Witness
open Sphere4D7Core Sphere4D7Stages
def stages : List Stage := [stage00,stage01,stage02,stage03,stage04,stage05,stage06,stage07,stage08,stage09,stage10,stage11,stage12,stage13,stage14,stage15,stage16,stage17,stage18,stage19,stage20,stage21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem accepted : allCertified stages=true := by
  simp only [allCertified,stages,List.all_cons,List.all_nil,Bool.true_and,stage00_ok,stage01_ok,stage02_ok,stage03_ok,stage04_ok,stage05_ok,stage06_ok,stage07_ok,stage08_ok,stage09_ok,stage10_ok,stage11_ok,stage12_ok,stage13_ok,stage14_ok,stage15_ok,stage16_ok,stage17_ok,stage18_ok,stage19_ok,stage20_ok,stage21_ok]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def initial : startOK stage00=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge0 : coverageStep stage00 stage01=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge1 : coverageStep stage01 stage02=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge2 : coverageStep stage02 stage03=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def edge3 : coverageStep stage03 stage04=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge4 : coverageStep stage04 stage05=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge5 : coverageStep stage05 stage06=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge6 : coverageStep stage06 stage07=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def edge7 : coverageStep stage07 stage08=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge8 : coverageStep stage08 stage09=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge9 : coverageStep stage09 stage10=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge10 : coverageStep stage10 stage11=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def edge11 : coverageStep stage11 stage12=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge12 : coverageStep stage12 stage13=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge13 : coverageStep stage13 stage14=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge14 : coverageStep stage14 stage15=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def edge15 : coverageStep stage15 stage16=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge16 : coverageStep stage16 stage17=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge17 : coverageStep stage17 stage18=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge18 : coverageStep stage18 stage19=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private def edge19 : coverageStep stage19 stage20=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge20 : coverageStep stage20 stage21=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
private theorem edge21 : coverageStep stage21 terminal=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem covered : coverage stages=true := by
  refine Bool.and_eq_true_iff.mpr ⟨initial,?_⟩
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] : List ℕ).all (fun r => coverageStep (stageAt stages r) (stageAt stages (r+1))) = true
  refine Bool.and_eq_true_iff.mpr ⟨edge0,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge1,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge2,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge3,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge4,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge5,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge6,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge7,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge8,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge9,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge10,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge11,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge12,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge13,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge14,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge15,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge16,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge17,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge18,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge19,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge20,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨edge21,?_⟩
  rfl

end Sphere4D7Witness

open Sphere4D7Witness
theorem OMA.solution : OMA.R_arxiv_2609_31689_R2.H3 := by
  intro X hn hu ha hb hc hd
  have hr : (X.card : ℝ) = 37 := by exact_mod_cast hn
  apply Sphere4D7VerifiedBridge.no_seven stages accepted covered X hn hu ha _ hc _
  · simpa only [hr, OMA.S_arxiv_2609_31689.kronecker, Sphere4Projection.delta] using hb
  · simpa only [hr, OMA.S_arxiv_2609_31689.kronecker, Sphere4Projection.delta] using hd
