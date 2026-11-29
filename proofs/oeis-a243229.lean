import OMAStatements.S_oeis_a243229
/-! Group the continuations by the preceding value and the number of earlier equal steps.
The coefficient tables give a finite polynomial certificate for the difference and boundary
equations. Telescoping those equations recovers the counting recursion. -/

namespace OMA.IsoscentCounting
open OMA.S_oeis_a243229
open PowerSeries

private abbrev limit : ℕ := 3

private structure RatData where
  num : List ℤ
  den : List ℤ

private abbrev Monomial := ℕ × ℕ × List ℤ

private structure TableData where
  den : List ℤ
  terms : List Monomial
  sums : List Monomial

private def betaData : ℕ → RatData
  | 0 => ⟨[1], [1]⟩
  | 1 => ⟨[1], [1, -1]⟩
  | 2 => ⟨[1, -1, -1], [1, -3, 2]⟩
  | 3 => ⟨[1, -4, 2, 6, -3, -3], [1, -7, 17, -16, 3, 2]⟩
  | _ => ⟨[1], [1]⟩

private def alphaData : ℕ → RatData
  | 0 => ⟨[1], [1, -1]⟩
  | 1 => ⟨[1, -1, -1], [1, -2]⟩
  | 2 => ⟨[1, -3, 0, 3], [1, -4, 3, 1]⟩
  | 3 => ⟨[1, -7, 14, -1, -19, 8, 5], [1, -8, 21, -18, -3, 5, 3]⟩
  | _ => ⟨[1], [1]⟩

private def data : ℕ → ℕ → TableData
  | 0, 0 => ⟨[1, -1],
      [(0, 0, [1])],
      [(0, 0, [1, -1])]⟩
  | 1, 0 => ⟨[1, -2, 1],
      [(0, 0, [-1]), (0, 1, [0, -1])],
      [(0, 1, [0, -1, 1])]⟩
  | 1, 1 => ⟨[1, -3, 2],
      [(0, 0, [1, -1])],
      [(0, 0, [1, -2])]⟩
  | 2, 0 => ⟨[2, -6, 6, -2],
      [(0, 0, [0, 2]), (0, 1, [0, 2, 1]), (0, 2, [0, 0, 1])],
      [(0, 1, [0, 0, 1, -1]), (0, 2, [0, 0, 1, -1])]⟩
  | 2, 1 => ⟨[1, -7, 18, -19, 3, 8, -4],
      [(0, 0, [-1, 3, -1, -4, 3, 1, -1]), (0, 1, [0, -1, 4, -6, 3, 1, -1]), (1, 0, [0, -1, 4, -4, -1, 2])],
      [(0, 0, [0, -1, 5, -7, 0, 4]), (0, 1, [0, -1, 5, -9, 6, 1, -2]), (1, 0, [0, -1, 5, -7, 0, 4])]⟩
  | 2, 2 => ⟨[1, -7, 17, -16, 3, 2],
      [(0, 0, [1, -4, 4, 1, -2])],
      [(0, 0, [1, -5, 6, 2, -4, -1])]⟩
  | 3, 0 => ⟨[6, -24, 36, -24, 6],
      [(0, 0, [0, 0, -6]), (0, 1, [0, 0, -9, -2]), (0, 2, [0, 0, -3, -3]), (0, 3, [0, 0, 0, -1])],
      [(0, 1, [0, 0, 0, -2, 2]), (0, 2, [0, 0, 0, -3, 3]), (0, 3, [0, 0, 0, -1, 1])]⟩
  | 3, 1 => ⟨[2, -22, 100, -236, 284, -96, -158, 178, -28, -40, 16],
      [(0, 0, [0, 4, -24, 52, -38, -26, 56, -16, -20, 12, 2, -2]), (0, 1, [0, 2, -11, 21, -5, -41, 57, -9, -32, 18, 3, -3]), (0, 2, [0, 0, 1, -7, 21, -33, 25, -1, -12, 6, 1, -1]), (1, 0, [0, 2, -11, 15, 17, -53, 19, 33, -20, -6, 4]), (1, 1, [0, 0, 2, -14, 38, -46, 12, 26, -20, -2, 4]), (2, 0, [0, 0, 1, -7, 17, -13, -9, 15, 0, -4])],
      [(0, 0, [0, 0, 2, -16, 46, -48, -14, 52, -8, -16]), (0, 1, [0, 0, 3, -22, 65, -94, 51, 34, -56, 12, 9, -2]), (0, 2, [0, 0, 1, -8, 27, -48, 43, -8, -18, 12, 1, -2]), (1, 0, [0, 0, 3, -24, 69, -72, -21, 78, -12, -24]), (1, 1, [0, 0, 2, -16, 50, -72, 32, 34, -38, 0, 8]), (2, 0, [0, 0, 1, -8, 23, -24, -7, 26, -4, -8])]⟩
  | 3, 2 => ⟨[1, -17, 125, -516, 1287, -1890, 1266, 539, -1717, 1167, -116, -177, 36, 12],
      [(0, 0, [-1, 11, -45, 64, 97, -490, 653, -120, -560, 523, -48, -132, 48]), (0, 1, [0, -1, 13, -73, 227, -409, 376, -11, -347, 309, -39, -81, 40, -4]), (1, 0, [0, -2, 26, -140, 394, -575, 262, 418, -642, 200, 152, -96, -3, 6])],
      [(0, 0, [0, -2, 28, -162, 488, -757, 357, 624, -945, 201, 337, -137, -48, 12, 3]), (0, 1, [0, -1, 14, -84, 277, -524, 494, 15, -527, 429, 14, -161, 45, 11, -2]), (1, 0, [0, -2, 28, -162, 488, -757, 357, 624, -945, 201, 337, -137, -48, 12, 3])]⟩
  | 3, 3 => ⟨[1, -15, 94, -317, 611, -638, 252, 100, -74, -39, 19, 6],
      [(0, 0, [1, -11, 47, -92, 56, 78, -128, 19, 51, -15, -6])],
      [(0, 0, [1, -12, 55, -112, 60, 128, -170, -29, 99, 12, -24, -9])]⟩
  | _, _ => ⟨[1], [], []⟩

private abbrev PS := PowerSeries ℚ
private abbrev K := FractionRing PS
private noncomputable def emb : PS →+* K := algebraMap _ _
private noncomputable abbrev x : K := emb (X : PS)

private lemma emb_inj : Function.Injective emb := IsFractionRing.injective PS K

private def horner {R : Type*} [Ring R] (x : R) : List ℤ → R
  | [] => 0
  | a::b => (a:R)+x*horner x b

private def num {R : Type*} [Ring R] (x u v : R) : List Monomial → R
  | [] => 0
  | (d,e,p)::ps => horner x p*u^d*v^e + num x u v ps

private lemma map_horner {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R) (p : List ℤ) :
    f (horner x p)=horner (f x) p := by
  induction p <;> simp [horner, *]

private lemma map_num {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x u v : R)
    (d : List Monomial) : f (num x u v d)=num (f x) (f u) (f v) d := by
  induction d with
  | nil => simp [num]
  | cons a d ih =>
    obtain ⟨m,n,p⟩ := a
    simp [num,map_horner,ih]

private lemma horner_const (l : List ℤ) :
    constantCoeff (horner (X:PS) l) = ((l.headD 0 : ℤ):ℚ) := by
  cases l <;> simp [horner]

private lemma horner_const_ne (l : List ℤ) (h : l.headD 0≠0) :
    constantCoeff (horner (X:PS) l) ≠ 0 := by
  rw [horner_const]
  exact_mod_cast h

private lemma horner_ne (l : List ℤ) (h : l.headD 0≠0) : horner x l≠0 := by
  intro e
  have eq : horner (X:PS) l=0 := emb_inj (by simpa only [map_horner,map_zero] using e)
  exact horner_const_ne l h (by rw [eq,map_zero])

private lemma map_inv (l : List ℤ) (hl : l.headD 0≠0) :
    emb ((horner (X:PS) l)⁻¹)=(horner x l)⁻¹ := by
  rw [←one_div]
  apply (eq_div_iff (horner_ne l hl)).mpr
  rw [←map_horner emb,←map_mul,PowerSeries.inv_mul_cancel _ (horner_const_ne _ hl),map_one]

private lemma beta_ne (n : ℕ) : (betaData n).den.headD 0≠0 := by
  unfold betaData
  split <;> decide

private lemma alpha_ne (n : ℕ) : (alphaData n).den.headD 0≠0 := by
  unfold alphaData
  split <;> decide

private lemma data_ne (j h : ℕ) : (data j h).den.headD 0≠0 := by
  unfold data
  split <;> decide

private noncomputable def beta (h : ℕ) : PS :=
  horner X (betaData h).num * (horner X (betaData h).den)⁻¹

private noncomputable def alpha (h : ℕ) : PS :=
  horner X (alphaData h).num * (horner X (alphaData h).den)⁻¹

private noncomputable def P (j h : ℕ) (u v : PS) : PS :=
  num X u v (data j h).terms * (horner X (data j h).den)⁻¹

private noncomputable def J (j h : ℕ) (u v : PS) : PS :=
  num X u v (data j h).sums * (horner X (data j h).den)⁻¹

private noncomputable def bk (h : ℕ) : K := horner x (betaData h).num / horner x (betaData h).den

private noncomputable def ak (h : ℕ) : K := horner x (alphaData h).num / horner x (alphaData h).den

private noncomputable def pk (j h : ℕ) (u v : K) : K := num x u v (data j h).terms / horner x (data j h).den

private noncomputable def jk (j h : ℕ) (u v : K) : K := num x u v (data j h).sums / horner x (data j h).den

private lemma emb_beta (h : ℕ) : emb (beta h)=bk h := by
  simp only [beta,bk,map_mul,map_horner,map_inv _ (beta_ne h),div_eq_mul_inv]

private lemma emb_alpha (h : ℕ) : emb (alpha h)=ak h := by
  simp only [alpha,ak,map_mul,map_horner,map_inv _ (alpha_ne h),div_eq_mul_inv]

private lemma emb_P (j h : ℕ) (u v : PS) : emb (P j h u v)=pk j h (emb u) (emb v) := by
  simp only [P,pk,map_num,map_mul,map_inv _ (data_ne j h),div_eq_mul_inv]

private lemma emb_J (j h : ℕ) (u v : PS) : emb (J j h u v)=jk j h (emb u) (emb v) := by
  simp only [J,jk,map_num,map_mul,map_inv _ (data_ne j h),div_eq_mul_inv]

private noncomputable def prev (j h : ℕ) (u v : PS) : PS := if j=0 then 0 else J (j-1) h u v
private noncomputable def prevK (j h : ℕ) (u v : K) : K := if j=0 then 0 else jk (j-1) h u v

private lemma emb_prev (j h : ℕ) (u v : PS) : emb (prev j h u v)=prevK j h (emb u) (emb v) := by
  by_cases h' : j=0 <;> simp [prev,prevK,h',emb_J]

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
private lemma cert_diff (j h : ℕ) (hj : j≤limit) (hh : h≤limit) (u v : K) :
    ak h*jk j h u (v+1)-jk j h u v=x*pk j h u v := by
  interval_cases j <;> interval_cases h <;>
    simp only [ak,jk,pk,alphaData,data,num,pow_one,pow_zero,mul_one,add_zero,zero_div,mul_zero,sub_zero]
  all_goals field_simp (disch := (first | apply horner_ne; decide | positivity))
  all_goals simp only [horner,Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,mul_zero,add_zero]
  all_goals ring

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
private lemma cert_update (j h : ℕ) (hj : j≤limit) (hh : h≤limit) (u v : K) :
    pk j h u v=x*bk h*pk j h (u+1) v+jk j h u v-ak h*prevK j h u (v+1) := by
  interval_cases j <;> interval_cases h <;>
    simp only [ak,bk,jk,pk,prevK,alphaData,betaData,data,
      Nat.reduceSub,num,pow_one,pow_zero,mul_one,add_zero,zero_div,mul_zero,sub_zero,
      Nat.reduceEqDiff,if_false,if_true]
  all_goals field_simp (disch := (first | apply horner_ne; decide | positivity))
  all_goals simp only [horner,Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,mul_zero,add_zero]
  all_goals ring

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 6000 in
private lemma cert_boundary (j h : ℕ) (hj : j≤limit) (hh : h≤limit) (u : K) :
    jk j h u 0 = (if j=0 ∧ h=0 then 1 else 0) +
      (if h=0 then 0 else ak (h-1)*prevK j (h-1) u (u+1)) := by
  interval_cases j <;> interval_cases h <;>
    simp only [jk,ak,prevK,alphaData,data,Nat.reduceSub,
      Nat.reduceEqDiff,if_false,if_true,and_true,and_false,num,
      pow_one,pow_zero,mul_one,mul_zero,zero_add,add_zero,zero_div]
  all_goals field_simp (disch := (first | apply horner_ne; decide | positivity))
  all_goals simp only [horner,Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,mul_zero,add_zero]
  all_goals ring

set_option maxHeartbeats 1500000 in
private lemma cert_shift (h : ℕ) (hh : h<limit) : bk (h+1)=bk h*ak h := by
  interval_cases h <;>
    simp only [bk,ak,betaData,alphaData,Nat.reduceAdd]
  all_goals field_simp (disch := (first | apply horner_ne; decide | positivity))
  all_goals simp only [horner,Int.cast_ofNat,Int.cast_neg,Int.cast_zero,Int.cast_one,mul_zero,add_zero]
  all_goals ring

private lemma diff (j h : ℕ) (hj : j≤limit) (hh : h≤limit) (u v : PS) :
    alpha h*J j h u (v+1)-J j h u v=X*P j h u v := by
  apply emb_inj
  simp only [map_mul,map_sub,map_add,map_one,emb_P,emb_alpha,emb_J]
  exact cert_diff j h hj hh (emb u) (emb v)

private lemma update (j h : ℕ) (hj : j≤limit) (hh : h≤limit) (u v : PS) :
    P j h u v=X*beta h*P j h (u+1) v+J j h u v-alpha h*prev j h u (v+1) := by
  apply emb_inj
  simp only [map_mul,map_sub,map_add,map_one,emb_P,emb_beta,emb_alpha,emb_J,emb_prev]
  exact cert_update j h hj hh (emb u) (emb v)

private lemma boundary (j h : ℕ) (hj : j≤limit) (hh : h≤limit) (u : PS) :
    J j h u 0=(if j=0 ∧ h=0 then 1 else 0) +
      (if h=0 then 0 else alpha (h-1)*prev j (h-1) u (u+1)) := by
  apply emb_inj
  by_cases e : h=0 <;>
    simpa only [map_mul,map_add,map_zero,map_one,emb_alpha,emb_J,emb_prev,apply_ite,e,if_true,if_false,
      and_true,and_false] using cert_boundary j h hj hh (emb u)

private lemma beta_shift (h : ℕ) (hh : h<limit) : beta (h+1)=beta h*alpha h := by
  apply emb_inj
  simp only [map_mul,emb_beta,emb_alpha]
  exact cert_shift h hh

private lemma beta_zero : beta 0=1 := by simp [beta,betaData,horner]

private lemma prev_last (j : ℕ) (hj : j≤limit) (u v : PS) : prev j limit u v=0 := by
  interval_cases j <;> simp [prev,J,limit,data,num]

private noncomputable def F (j n i : ℕ) : PS :=
  ∑ h ∈ Finset.range (limit+1), beta h^n*alpha h^i*P j h n i

private noncomputable def G (j n i : ℕ) : PS :=
  ∑ h ∈ Finset.range (limit+1), beta h^n*alpha h^i*J j h n i

private noncomputable def prevF (j n i : ℕ) : PS := if j=0 then 0 else F (j-1) n i
private noncomputable def prevG (j n i : ℕ) : PS := if j=0 then 0 else G (j-1) n i

private lemma prevG_sum (j n i : ℕ) :
    prevG j n i = ∑ h ∈ Finset.range (limit+1), beta h^n*alpha h^i*prev j h n i := by
  by_cases h : j=0 <;> simp [prevG,prev,G,h]

private lemma increment (j n i : ℕ) (hj : j≤ limit) :
    G j n (i+1)-G j n i=X*F j n i := by
  rw [G,G,F,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  have b : h≤ limit := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  simp only [Nat.cast_add,Nat.cast_one,pow_succ]
  linear_combination beta h^n*alpha h^i*diff j h hj b n i

private lemma lower (j n i : ℕ) (hj : j≤ limit) :
    X*(∑ k ∈ Finset.range i, F j n k)=G j n i-G j n 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ,mul_add,ih,←increment j n i hj]
    ring

private lemma upper (j n i : ℕ) (hj : j≤ limit) (hi : i≤ n) :
    X*(∑ k ∈ Finset.Ico (i+1) (n+1), prevF j n k) =
      prevG j n (n+1)-prevG j n (i+1) := by
  by_cases h : j=0
  · simp [h,prevF,prevG]
  · simp only [prevF,prevG,if_neg h]
    have e := Finset.sum_range_add_sum_Ico (fun k => F (j-1) n k) (show i+1≤ n+1 by omega)
    have ex := congrArg (X*·) e
    rw [mul_add,lower _ _ _ (by omega),lower _ _ _ (by omega)] at ex
    linear_combination ex

private lemma F_evolve (j n i : ℕ) (hj : j≤ limit) :
    F j n i=X*F j (n+1) i+G j n i-prevG j n (i+1) := by
  simp only [F,G,prevG_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h hh
  have b : h≤ limit := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  simp only [Nat.cast_add,Nat.cast_one,pow_succ]
  linear_combination beta h^n*alpha h^i*update j h hj b n i

private lemma G_boundary (j n : ℕ) (hj : j≤ limit) :
    G j n 0=(if j=0 then 1 else 0)+prevG j n (n+1) := by
  calc
    G j n 0 =
        ∑ h ∈ Finset.range (limit+1),
          (if h=0 then (if j=0 then 1 else 0)
            else beta h^n*alpha (h-1)*prev j (h-1) n (n+1)) := by
      simp only [G,pow_zero,mul_one,Nat.cast_zero]
      apply Finset.sum_congr rfl
      intro h hh
      rw [boundary j h hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))]
      by_cases he : h=0 <;> simp [he,beta_zero,mul_assoc]
    _ = (∑ h ∈ Finset.range limit, beta (h+1)^n*alpha h*prev j h n (n+1)) +
        (if j=0 then 1 else 0) := by
      rw [Finset.sum_range_succ']
      simp
    _ = _ := by
      simp only [prevG_sum,Nat.cast_add,Nat.cast_one]
      rw [Finset.sum_range_succ (fun h => beta h^n*alpha h^(n+1)*prev j h n (n+1)) limit,
        prev_last j hj,mul_zero,add_zero,add_comm (a:=(if j=0 then (1:PS) else 0))]
      congr 1
      apply Finset.sum_congr rfl
      intro h hh
      rw [beta_shift h (Finset.mem_range.mp hh),mul_pow,pow_succ]
      ring

private lemma split_terms (j n i : ℕ) (hi : i≤ n) :
    (∑ k ∈ Finset.range (n+1), if i< k then prevF j n k
        else F j (if k=i then n+1 else n) k) =
      F j (n+1) i + (∑ k ∈ Finset.range i, F j n k) +
        ∑ k ∈ Finset.Ico (i+1) (n+1), prevF j n k := by
  have e : (∑ k ∈ Finset.range (n+1), if i< k then prevF j n k
        else F j (if k=i then n+1 else n) k) =
      ∑ k ∈ Finset.range (n+1),
        ((if k=i then F j (n+1) i else 0) + (if k< i then F j n k else 0) +
          (if i< k then prevF j n k else 0)) := by
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h,ne_of_gt h,not_lt_of_gt h]
    · simp
    · simp [h,ne_of_lt h,not_lt_of_gt h]
  rw [e,Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter]
  have h₁ : (Finset.range (n+1)).filter (fun k => k< i)=Finset.range i := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  have h₂ : (Finset.range (n+1)).filter (fun k => i< k)=Finset.Ico (i+1) (n+1) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    omega
  rw [h₁,h₂,Finset.sum_filter,Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr (show i< n+1 by omega)]

private lemma F_step (j n i : ℕ) (hj : j≤ limit) (hi : i≤ n) :
    F j n i=(if j=0 then 1 else 0)+X*(∑ k ∈ Finset.range (n+1),
      if i< k then prevF j n k else F j (if k=i then n+1 else n) k) := by
  rw [split_terms j n i hi,mul_add,mul_add,lower _ _ _ hj,upper _ _ _ hj hi]
  linear_combination F_evolve j n i hj + G_boundary j n hj

private lemma coefficients (d j t i : ℕ) (hj : j≤ limit) (hi : i≤ t+1) :
    (PowerSeries.coeff d) (F j (t+1) i)=(ways d i t j:ℚ) := by
  induction d generalizing j t i with
  | zero =>
    rw [F_step j (t+1) i hj hi,ways]
    simp only [map_add,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,
      PowerSeries.constantCoeff_X,zero_mul,add_zero]
    split <;> simp
  | succ d ih =>
    rw [F_step j (t+1) i hj hi,ways,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    simp only [map_add,PowerSeries.coeff_succ_X_mul,map_sum,Nat.cast_sum]
    have he : (PowerSeries.coeff (d+1)) (if j=0 then (1:PS) else 0)=0 := by
      split <;> simp [PowerSeries.coeff_one]
    rw [he,zero_add]
    apply Finset.sum_congr rfl
    intro k hk
    have h : k≤ t+1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases e : i< k
    · by_cases p : j=0
      · simp [e,p,prevF]
      · simp only [e,p,prevF,if_pos]
        exact ih (j-1) t k (by omega) h
    · by_cases p : k=i
      · simp only [if_neg e,if_pos p]
        exact ih j (t+1) k hj (by omega)
      · simp only [if_neg e,if_neg p]
        exact ih j t k hj h

private noncomputable def series : PS := X*F limit 1 0

private lemma seq_coeff (n : ℕ) : (PowerSeries.coeff n) series=(a n:ℚ) := by
  cases n with
  | zero => simp [series,a,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [series,PowerSeries.coeff_succ_X_mul,a]
    push_cast
    exact coefficients n limit 0 0 le_rfl (by decide)

private lemma horner_coeff (n : ℕ) (l : List ℤ) :
    (PowerSeries.coeff n) (horner (X:PS) l)=((l[n]?.getD 0:ℤ):ℚ) := by
  induction l generalizing n with
  | nil => simp [horner]
  | cons i l ih =>
    have e : (i:PS)=PowerSeries.C (i:ℚ) := by simp only [map_intCast]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,horner,map_add,map_mul,
        PowerSeries.constantCoeff_X,zero_mul,add_zero,map_intCast]
      rfl
    | succ n =>
      rw [horner,e,map_add,PowerSeries.coeff_C,if_neg n.succ_ne_zero,zero_add,
        PowerSeries.coeff_succ_X_mul,ih]
      rfl


private def addPoly : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::addPoly p q

private def scalePoly (a : ℤ) := List.map (a * ·)

private def mulPoly : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::p, q => addPoly (scalePoly a q) (0::mulPoly p q)

private lemma eval_add {R : Type*} [CommRing R] (z : R) (p q : List ℤ) :
    horner z (addPoly p q) = horner z p + horner z q := by
  induction p generalizing q with
  | nil => simp [addPoly,horner]
  | cons a p ih =>
    cases q with
    | nil => simp [addPoly,horner]
    | cons b q => simp [addPoly,horner,ih]; ring

private lemma eval_scale {R : Type*} [CommRing R] (z : R) (c : ℤ) (p : List ℤ) :
    horner z (scalePoly c p) = (c:R)*horner z p := by
  induction p with
  | nil => simp [scalePoly,horner]
  | cons a p ih =>
    simp only [scalePoly,List.map_cons,horner,Int.cast_mul] at ih ⊢
    rw [ih]
    ring

private lemma eval_mul {R : Type*} [CommRing R] (z : R) (p q : List ℤ) :
    horner z (mulPoly p q) = horner z p * horner z q := by
  induction p with
  | nil => simp [mulPoly,horner]
  | cons a p ih =>
    rw [mulPoly,eval_add,eval_scale,horner,ih,horner]
    push_cast
    ring

private def constMono : List Monomial → List ℤ
  | [] => []
  | (_,e,p)::ps => if e=0 then addPoly p (constMono ps) else constMono ps

private lemma eval_constMono (p : List Monomial) : horner x (constMono p) = num x 1 0 p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨d,e,q⟩ := a
    cases e <;> simp [constMono,num,eval_add,ih]

private def component (h : ℕ) : RatData :=
  ⟨mulPoly (betaData h).num (constMono (data limit h).terms),
    mulPoly (betaData h).den (data limit h).den⟩

private def addRat (p q : RatData) : RatData :=
  ⟨addPoly (mulPoly p.num q.den) (mulPoly q.num p.den), mulPoly p.den q.den⟩

private noncomputable def evalRat (p : RatData) : K := horner x p.num / horner x p.den

private lemma eval_addRat (p q : RatData) (hp : horner x p.den≠0) (hq : horner x q.den≠0) :
    evalRat (addRat p q)=evalRat p+evalRat q := by
  simp only [evalRat,addRat,eval_add,eval_mul]
  field_simp

private lemma component_ne (h : ℕ) : horner x (component h).den ≠ 0 := by
  rw [component,eval_mul]
  exact mul_ne_zero (horner_ne _ (beta_ne _)) (horner_ne _ (data_ne _ _))

private lemma eval_component (h : ℕ) : evalRat (component h)=bk h*pk limit h 1 0 := by
  simp only [evalRat,component,bk,pk,eval_mul,eval_constMono,mul_div_mul_comm]

private def initialRat : ℕ → RatData
  | 0 => ⟨[],[1]⟩
  | h+1 => addRat (initialRat h) (component h)

private lemma prefix_ne (h : ℕ) : horner x (initialRat h).den ≠ 0 := by
  induction h with
  | zero => simp [initialRat,horner]
  | succ h ih =>
    rw [initialRat,addRat,eval_mul]
    exact mul_ne_zero ih (component_ne _)

private lemma eval_prefix (h : ℕ) : evalRat (initialRat h)=∑ i ∈ Finset.range h, bk i*pk limit i 1 0 := by
  induction h with
  | zero => simp [evalRat,initialRat,horner]
  | succ h ih => rw [initialRat,eval_addRat _ _ (prefix_ne _) (component_ne _),ih,eval_component,Finset.sum_range_succ]

private def trim (p : List ℤ) : List ℤ :=
  match p with
  | [] => []
  | a::as =>
      let t := trim as
      if a = 0 ∧ t = [] then [] else a::t

private lemma eval_trim (p : List ℤ) : horner x (trim p)=horner x p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    rw [trim]
    split
    · rename_i h
      rcases h with ⟨rfl,h⟩
      rw [h] at ih
      simp only [horner,Int.cast_zero,←ih,mul_zero,zero_add]
    · rw [horner,ih,horner]

set_option maxRecDepth 70000 in
set_option maxHeartbeats 4000000 in
private lemma numerical : trim (0 :: mulPoly (initialRat (limit+1)).num denominator) =
    trim (mulPoly numerator (initialRat (limit+1)).den) := by decide +kernel

private lemma gf_exact : series*horner X denominator=horner X numerator := by
  apply emb_inj
  simp only [series,F,map_mul,map_sum,map_horner,emb_beta,emb_P,
    Nat.cast_one,Nat.cast_zero,map_one,map_zero,pow_zero,pow_one,mul_one]
  rw [←eval_prefix]
  have eq := congrArg (horner x) numerical
  rw [eval_trim,eval_trim,eval_mul,horner,eval_mul,Int.cast_zero,zero_add] at eq
  rw [evalRat]
  field_simp [prefix_ne]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using eq

private lemma convolution (n : ℕ) :
    ((List.range (n+1)).map fun k => denominator[k]?.getD 0 * a (n-k)).sum =
      numerator[n]?.getD 0 := by
  have e : horner X denominator*series=horner X numerator := by rw [mul_comm,gf_exact]
  have h := congrArg (PowerSeries.coeff n) e
  simp only [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,horner_coeff,seq_coeff] at h
  rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  exact_mod_cast h

end OMA.IsoscentCounting

open OMA.IsoscentCounting in
theorem OMA.solution : type_of% @OMA.S_oeis_a243229.main := convolution
