import OMAStatements.S_oeis_a126617

namespace P

open OMA.S_oeis_a126617 PowerSeries

lemma cMr (f g : PowerSeries ℚ) (n : ℕ) :
    coeff n (f*g) =
      ∑ i ∈ Finset.range (n+1),coeff i f*coeff (n - i) g := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f*coeff j g) n

lemma cX0 (f : PowerSeries ℚ) :
    coeff 0 (X*f)=0 := by
  rw [cMr]
  simp

lemma cXs (f : PowerSeries ℚ) (n : ℕ) :
    coeff (n+1) (X*f)=coeff n f := by
  rw [cMr,Finset.sum_eq_single 1]
  · simp
  · intro b _ hb
    rw [coeff_X,if_neg hb,zero_mul]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))

lemma cIs (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (invOneSub f)=invOneSubAux f n := by
  unfold invOneSub; simp

lemma o1S (f : PowerSeries ℚ) :
    (1 - X*f)*invOneSub f=1 := by
  ext n
  rw [sub_mul,one_mul,map_sub]
  cases n with
  | zero =>
    rw [mul_assoc,cX0,coeff_one,if_pos rfl,cIs]
    simp [invOneSubAux]
  | succ m =>
    rw [coeff_one,if_neg (Nat.succ_ne_zero m),cIs,invOneSubAux]
    rw [mul_assoc,cXs,cMr]
    have hsum : ∑ i ∈ Finset.range (m+1),
          coeff i f*coeff (m - i) (invOneSub f) =
        ∑ i ∈ Finset.range (m+1),
          coeff i f*invOneSubAux f (m - i) :=
      Finset.sum_congr rfl (fun i _ => by rw [cIs])
    rw [hsum,sub_self]

lemma mIu (f : PowerSeries ℚ) (hc0 : coeff 0 f=1) :
    f*invUnit1 f=1 := by
  have h1 : 1 - X*mk (fun n => -coeff (n+1) f)=f := by
    ext n
    rw [map_sub]
    cases n with
    | zero => rw [coeff_one,if_pos rfl,cX0,sub_zero,hc0]
    | succ m =>
      rw [coeff_one,if_neg (Nat.succ_ne_zero m),cXs,
        coeff_mk,zero_sub,neg_neg]
  unfold invUnit1
  conv_lhs => arg 1; rw [← h1]
  exact o1S _

lemma c0U (f : PowerSeries ℚ) :
    coeff 0 (invUnit1 f)=1 := by
  unfold invUnit1; rw [cIs]; simp [invOneSubAux]

lemma iUq (f g : PowerSeries ℚ) (hc0 : coeff 0 f=1)
    (h : f*g=1) : g=invUnit1 f := by
  have h1 := mIu f hc0
  calc
    g=1*g := (one_mul g).symm
    _=(f*invUnit1 f)*g := by rw [h1]
    _=invUnit1 f*(f*g) := by ring
    _=invUnit1 f*1 := by rw [h]
    _=invUnit1 f := mul_one _

lemma iSl (f g : PowerSeries ℚ) (m : ℕ)
    (h : ∀ i < m,coeff i f=coeff i g) :
    ∀ n ≤ m,coeff n (invOneSub f)=coeff n (invOneSub g) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnm
    rw [cIs,cIs]
    cases n with
    | zero => simp [invOneSubAux]
    | succ k =>
      simp only [invOneSubAux]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hilt : i < k+1 := Finset.mem_range.mp hi
      have h1 : coeff i f=coeff i g := h i (by omega)
      have h2 : invOneSubAux f (k - i)=invOneSubAux g (k - i) := by
        rw [← cIs,← cIs]
        exact ih (k - i) (by omega) (by omega)
      rw [h1,h2]

lemma iUl (f g : PowerSeries ℚ) (m : ℕ)
    (h : ∀ i ≤ m,coeff i f=coeff i g) :
    ∀ n ≤ m,coeff n (invUnit1 f)=coeff n (invUnit1 g) := by
  unfold invUnit1
  refine iSl _ _ m (fun i hi => ?_)
  simp only [coeff_mk]
  rw [h (i+1) (by omega)]

lemma mCl (f1 f2 g1 g2 : PowerSeries ℚ) (m : ℕ)
    (hf : ∀ i ≤ m,coeff i f1=coeff i f2)
    (hg : ∀ i ≤ m,coeff i g1=coeff i g2) :
    ∀ n ≤ m,coeff n (f1*g1)=coeff n (f2*g2) := by
  intro n hn
  rw [cMr,cMr]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hf i (by omega),hg (n - i) (by omega)]

lemma sP0 (q : ℚ) : seqP q 0=1 := by
  simp [seqP,bellNum]

lemma sPs (q : ℚ) (n : ℕ) :
    seqP q (n+1)=q*seqP q n+seqP (q+1) n := by
  unfold seqP
  -- Rewrite seqP q (n+1) using Pascal's identity C(n+1,i)=C(n,i)+C(n,i-1)
  have hlhs : ∑ i ∈ Finset.range (n+2),
        q ^ (n+1 - i)*(bellNum i : ℚ)*(Nat.choose (n+1) i : ℚ) =
      q*(∑ i ∈ Finset.range (n+1),q ^ (n - i)*(bellNum i : ℚ)*(Nat.choose n i : ℚ)) +
      ∑ i ∈ Finset.range (n+1),q ^ (n - i)*(bellNum (i+1) : ℚ)*(Nat.choose n i : ℚ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
    have hsplit : ∑ i ∈ Finset.range (n+1),
          q ^ (n+1 - (i+1))*(bellNum (i+1) : ℚ)*(Nat.choose (n+1) (i+1) : ℚ) =
        (∑ i ∈ Finset.range (n+1),
          q ^ (n - i)*(bellNum (i+1) : ℚ)*(Nat.choose n (i+1) : ℚ)) +
        (∑ i ∈ Finset.range (n+1),
          q ^ (n - i)*(bellNum (i+1) : ℚ)*(Nat.choose n i : ℚ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hsub : n+1 - (i+1)=n - i := by omega
      rw [hsub,Nat.choose_succ_succ]
      push_cast
      ring
    rw [hsplit]
    have hfirst : (∑ i ∈ Finset.range (n+1),
          q ^ (n - i)*(bellNum (i+1) : ℚ)*(Nat.choose n (i+1) : ℚ)) +
        q ^ (n+1)*(bellNum 0 : ℚ) =
        q*(∑ i ∈ Finset.range (n+1),q ^ (n - i)*(bellNum i : ℚ)*(Nat.choose n i : ℚ)) := by
      rw [Finset.sum_range_succ]
      have hzero : Nat.choose n (n+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
      simp only [hzero,Nat.cast_zero,mul_zero,add_zero]
      rw [Finset.mul_sum,Finset.sum_range_succ']
      simp only [Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
      have h1 : q*(q ^ n*(bellNum 0 : ℚ))=q ^ (n+1)*(bellNum 0 : ℚ) := by
        rw [pow_succ']; ring
      rw [h1]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hilt : i < n := Finset.mem_range.mp hi
      have hpow : q ^ (n - i)=q*q ^ (n - (i+1)) := by
        rw [← pow_succ',show n - (i+1)+1=n - i by omega]
      rw [hpow]; ring
    linarith
  rw [hlhs]
  congr 1
  -- Show ∑_{i=0}^n q^(n-i)*B(i+1)*C(n,i)=∑_{j=0}^n (q+1)^(n-j)*B(j)*C(n,j)
  have hbell : ∀ i : ℕ,(bellNum (i+1) : ℚ) =
      ∑ j ∈ Finset.range (i+1),(Nat.choose i j : ℚ)*(bellNum j : ℚ) := by
    intro i
    simp only [bellNum,Nat.cast_sum,Nat.cast_mul]
    exact Fin.sum_univ_eq_sum_range (fun j => (Nat.choose i j : ℚ)*(bellNum j : ℚ)) (i+1)
  simp_rw [hbell]
  have hswap : ∑ i ∈ Finset.range (n+1),
        q ^ (n - i)*(∑ j ∈ Finset.range (i+1),(Nat.choose i j : ℚ)*(bellNum j : ℚ)) *
          (Nat.choose n i : ℚ) =
      ∑ j ∈ Finset.range (n+1),
        (∑ i ∈ Finset.range (n+1),
          if j ≤ i then q ^ (n - i)*(Nat.choose i j : ℚ)*(bellNum j : ℚ)*(Nat.choose n i : ℚ)
          else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.mul_sum,Finset.sum_mul]
    have hsub : Finset.range (i+1) ⊆ Finset.range (n+1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [if_pos hjle]; ring
    · intro j _ hjnot
      have hgt : ¬ j ≤ i := by simp only [Finset.mem_range] at hjnot; omega
      rw [if_neg hgt]
  rw [hswap]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  -- Reindex i=j+r,r ∈ range (n - j+1) via `sum_filter`
  have hfilter : (∑ i ∈ Finset.range (n+1),
        if j ≤ i then q ^ (n - i)*(Nat.choose i j : ℚ)*(bellNum j : ℚ)*(Nat.choose n i : ℚ)
        else 0) =
      ∑ i ∈ (Finset.range (n+1)).filter (fun i => j ≤ i),
        q ^ (n - i)*(Nat.choose i j : ℚ)*(bellNum j : ℚ)*(Nat.choose n i : ℚ) := by
    rw [Finset.sum_filter]
  rw [hfilter]
  have hbij : ∑ i ∈ (Finset.range (n+1)).filter (fun i => j ≤ i),
        q ^ (n - i)*(Nat.choose i j : ℚ)*(bellNum j : ℚ)*(Nat.choose n i : ℚ) =
      ∑ r ∈ Finset.range (n - j+1),
        q ^ (n - j - r)*(Nat.choose (n - j) r : ℚ)*(bellNum j : ℚ)*(Nat.choose n j : ℚ) := by
    symm
    refine Finset.sum_nbij (fun r => j+r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter,Finset.mem_range] at hr ⊢
      omega
    · intro r1 _ r2 _ h; dsimp only at h; omega
    · intro i hi
      simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_range] at hi
      refine ⟨i - j,by simp only [Finset.mem_coe,Finset.mem_range]; omega,?_⟩
      dsimp only; omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      have hsub : n - (j+r)=n - j - r := by omega
      have hch : Nat.choose n (j+r)*Nat.choose (j+r) j =
          Nat.choose n j*Nat.choose (n - j) r := by
        have h1 : Nat.choose n (j+r)*Nat.choose (j+r) j =
            Nat.choose n j*Nat.choose (n - j) (j+r - j) :=
          Nat.choose_mul (n := n) (k := j+r) (s := j) (by omega)
        have h2 : j+r - j=r := by omega
        rw [h2] at h1
        exact h1
      have hchq : (Nat.choose n (j+r) : ℚ)*(Nat.choose (j+r) j : ℚ) =
          (Nat.choose n j : ℚ)*(Nat.choose (n - j) r : ℚ) := by
        exact_mod_cast hch
      rw [hsub]
      linear_combination -(q ^ (n - j - r)*(bellNum j : ℚ))*hchq
  rw [hbij]
  have hbin : (1+q) ^ (n - j) =
      ∑ r ∈ Finset.range (n - j+1),(1 : ℚ) ^ r*q ^ (n - j - r)*(Nat.choose (n - j) r : ℚ) :=
    add_pow 1 q (n - j)
  have hbin2 : (q+1) ^ (n - j) =
      ∑ r ∈ Finset.range (n - j+1),q ^ (n - j - r)*(Nat.choose (n - j) r : ℚ) := by
    rw [add_comm q 1,hbin]
    refine Finset.sum_congr rfl (fun r _ => by simp)
  rw [hbin2,Finset.sum_mul,Finset.sum_mul]

noncomputable def uS (p : ℚ) (k : ℕ) : PowerSeries ℚ :=
  mk (fun n => seqP (p+(k : ℚ)) n)

noncomputable def sS (p : ℚ) (k : ℕ) : PowerSeries ℚ :=
  1+X*uS p k

lemma c0s (p : ℚ) (k : ℕ) :
    coeff 0 (sS p k)=1 := by
  unfold sS
  rw [map_add,coeff_one,if_pos rfl,cX0,add_zero]

lemma cSs (p : ℚ) (k n : ℕ) :
    coeff (n+1) (sS p k)=seqP (p+(k : ℚ)) n := by
  unfold sS uS
  rw [map_add,coeff_one,if_neg (Nat.succ_ne_zero n),zero_add,cXs,
    coeff_mk]

lemma sRc (p : ℚ) (k : ℕ) :
    (1 - C (p+(k : ℚ))*X)*(sS p k - 1) =
      X*sS p (k+1) := by
  ext n
  have hsub : sS p k - 1=X*uS p k := by
    unfold sS; ring
  rw [hsub]
  cases n with
  | zero =>
    rw [sub_mul,one_mul,map_sub,cX0,mul_assoc,
      coeff_C_mul,cX0,mul_zero,sub_zero,cX0]
  | succ m =>
    rw [sub_mul,one_mul,map_sub,cXs,mul_assoc,coeff_C_mul,
      cXs,cXs]
    cases m with
    | zero =>
      rw [cX0,mul_zero,sub_zero,c0s]
      unfold uS; rw [coeff_mk,sP0]
    | succ r =>
      rw [cXs,cSs]
      unfold uS
      rw [coeff_mk,coeff_mk]
      have hcast : p+((k+1 : ℕ) : ℚ)=(p+(k : ℚ))+1 := by push_cast; ring
      rw [hcast,sPs (p+(k : ℚ)) r]
      ring

/-- Exact continued-fraction tail `G_p(k)=X+(1 - (k - 1+p)*X) / S_p(k)`. -/
noncomputable def gS (p : ℚ) (k : ℕ) : PowerSeries ℚ :=
  X+(1 - C ((k : ℚ) - 1+p)*X)*invUnit1 (sS p k)

lemma c0g (p : ℚ) (k : ℕ) :
    coeff 0 (gS p k)=1 := by
  unfold gS
  rw [map_add,coeff_X,if_neg (by decide : (0 : ℕ) ≠ 1),zero_add,
    sub_mul,one_mul,map_sub,c0U,mul_assoc,coeff_C_mul,
    cX0,mul_zero,sub_zero]

lemma gSt (p : ℚ) (k : ℕ) :
    gS p k =
      1+C (2 - p - (k : ℚ))*X +
        X*(C ((k : ℚ) - 1+p)*X - 1) *
          invUnit1 (gS p (k+1)) := by
  have hinvS1 : sS p (k+1)*invUnit1 (sS p (k+1))=1 :=
    mIu (sS p (k+1)) (c0s p (k+1))
  have hinvS0 : sS p k*invUnit1 (sS p k)=1 :=
    mIu (sS p k) (c0s p k)
  have hinvG1 : gS p (k+1)*invUnit1 (gS p (k+1))=1 :=
    mIu (gS p (k+1)) (c0g p (k+1))
  have hrec := sRc p k
  -- Step 1: (sS p k - 1)*(gS p (k+1) - X)=X
  have hg1_sub : gS p (k+1) - X =
      (1 - C (p+(k : ℚ))*X)*invUnit1 (sS p (k+1)) := by
    unfold gS
    have hcoeff : ((k+1 : ℕ) : ℚ) - 1+p=p+(k : ℚ) := by push_cast; ring
    rw [hcoeff]; ring
  have hkey : sS p k*(gS p (k+1) - X)=gS p (k+1) := by
    have hprod : (sS p k - 1)*(gS p (k+1) - X)=X := by
      calc
        (sS p k - 1)*(gS p (k+1) - X)
         =((1 - C (p+(k : ℚ))*X)*(sS p k - 1)) *
              invUnit1 (sS p (k+1)) := by rw [hg1_sub]; ring
        _=(X*sS p (k+1))*invUnit1 (sS p (k+1)) := by rw [hrec]
        _=X*(sS p (k+1)*invUnit1 (sS p (k+1))) := by ring
        _=X*1 := by rw [hinvS1]
        _=X := mul_one _
    linear_combination hprod
  -- Step 2: invUnit1 (sS p k)=1 - X*invUnit1 (gS p (k+1))
  have hinv_eq : invUnit1 (sS p k)=1 - X*invUnit1 (gS p (k+1)) := by
    have hmul : sS p k*(1 - X*invUnit1 (gS p (k+1)))=1 := by
      calc
        sS p k*(1 - X*invUnit1 (gS p (k+1)))
         =sS p k*((gS p (k+1) - X)*invUnit1 (gS p (k+1))) := by
              rw [sub_mul,hinvG1]
        _=(sS p k*(gS p (k+1) - X))*invUnit1 (gS p (k+1)) := by
              ring
        _=gS p (k+1)*invUnit1 (gS p (k+1)) := by rw [hkey]
        _=1 := hinvG1
    exact (iUq (sS p k) _ (c0s p k) hmul).symm
  -- Step 3: substitute hinv_eq into gS p k
  conv_lhs => unfold gS
  rw [hinv_eq]
  have hc_lin : C (2 - p - (k : ℚ))=1 - C ((k : ℚ) - 1+p) := by
    rw [← map_one C,← map_sub]
    congr 1; ring
  rw [hc_lin]
  ring

lemma cFg (p : ℚ) (k d : ℕ) :
    cfFold p k d (gS p (k+d))=gS p k := by
  induction d generalizing k with
  | zero => simp [cfFold]
  | succ d ih =>
    simp only [cfFold]
    have h1 := ih (k+1)
    rw [show k+1+d=k+(d+1) by omega] at h1
    rw [h1]
    exact (gSt p k).symm

lemma cFc (p : ℚ) (k d : ℕ) (t1 t2 : PowerSeries ℚ)
    (hc0 : coeff 0 t1=coeff 0 t2) :
    ∀ n ≤ d,coeff n (cfFold p k d t1)=coeff n (cfFold p k d t2) := by
  induction d generalizing k with
  | zero =>
    intro n hn
    have : n=0 := by omega
    subst this
    simpa [cfFold] using hc0
  | succ d ih =>
    intro n hn
    simp only [cfFold,map_add]
    congr 1
    have hrec : ∀ i ≤ d,coeff i (cfFold p (k+1) d t1) =
        coeff i (cfFold p (k+1) d t2) := ih (k+1)
    have hinv : ∀ i ≤ d,
        coeff i (invUnit1 (cfFold p (k+1) d t1)) =
          coeff i (invUnit1 (cfFold p (k+1) d t2)) :=
      iUl _ _ d hrec
    cases n with
    | zero =>
      rw [mul_assoc,cX0,mul_assoc,cX0]
    | succ m =>
      rw [mul_assoc,cXs,mul_assoc,cXs]
      exact mCl _ _ _ _ d (fun _ _ => rfl) hinv m (by omega)

lemma cAe (p : ℚ) :
    (1+C (1 - p)*X)*invUnit1 (gS p 0 - X) =
      sS p 0 := by
  have hinvS0 : sS p 0*invUnit1 (sS p 0)=1 :=
    mIu (sS p 0) (c0s p 0)
  have hg0 : gS p 0 - X =
      (1+C (1 - p)*X)*invUnit1 (sS p 0) := by
    unfold gS
    have hc : C ((0 : ℕ) - 1+p : ℚ)=-C (1 - p) := by
      rw [← map_neg]; congr 1; push_cast; ring
    rw [hc]; ring
  have hc0 : coeff 0 (gS p 0 - X)=1 := by
    rw [map_sub,c0g,coeff_X,if_neg (by decide : (0 : ℕ) ≠ 1),sub_zero]
  have hinvG0 : (gS p 0 - X)*invUnit1 (gS p 0 - X)=1 :=
    mIu _ hc0
  calc
    (1+C (1 - p)*X)*invUnit1 (gS p 0 - X)
     =sS p 0*(((1+C (1 - p)*X)*invUnit1 (sS p 0)) *
          invUnit1 (gS p 0 - X)) := by
          calc
            (1+C (1 - p)*X)*invUnit1 (gS p 0 - X)
             =1*((1+C (1 - p)*X)*invUnit1 (gS p 0 - X)) :=
                (one_mul _).symm
            _=(sS p 0*invUnit1 (sS p 0)) *
                  ((1+C (1 - p)*X)*invUnit1 (gS p 0 - X)) := by
                rw [hinvS0]
            _=sS p 0*(((1+C (1 - p)*X)*invUnit1 (sS p 0)) *
                  invUnit1 (gS p 0 - X)) := by ring
    _=sS p 0*((gS p 0 - X)*invUnit1 (gS p 0 - X)) := by
          rw [← hg0]
    _=sS p 0*1 := by rw [hinvG0]
    _=sS p 0 := mul_one _

theorem solution :
    ∀ (p : ℚ) (n d : ℕ),n+1 ≤ d →
      coeff 0 (cfApprox p d)=1 ∧
      coeff (n+1) (cfApprox p d)=seqP p n := by
  intro p n d hd
  have hc0_tail : coeff 0 (1 : PowerSeries ℚ) =
      coeff 0 (gS p (0+d)) := by
    rw [coeff_one,if_pos rfl,c0g]
  have hcf : ∀ i ≤ d,coeff i (cfFold p 0 d 1)=coeff i (gS p 0) := by
    intro i hi
    rw [← cFg p 0 d]
    exact cFc p 0 d 1 (gS p (0+d)) hc0_tail i hi
  have hsub : ∀ i ≤ d,
      coeff i (cfFold p 0 d 1 - X) =
        coeff i (gS p 0 - X) := by
    intro i hi
    rw [map_sub,map_sub,hcf i hi]
  have hinv : ∀ i ≤ d,
      coeff i (invUnit1 (cfFold p 0 d 1 - X)) =
        coeff i (invUnit1 (gS p 0 - X)) :=
    iUl _ _ d hsub
  have hmul : ∀ i ≤ d,
      coeff i (cfApprox p d)=coeff i (sS p 0) := by
    intro i hi
    unfold cfApprox
    rw [← cAe p]
    exact mCl _ _ _ _ d (fun _ _ => rfl) hinv i hi
  constructor
  · rw [hmul 0 (by omega),c0s]
  · rw [hmul (n+1) hd,cSs]
    simp

end P

theorem OMA.solution : type_of% @OMA.S_oeis_a126617.main :=
  P.solution
