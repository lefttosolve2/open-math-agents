import OMAReductions.R_Erdos976_erdos_976_parts_i_R1_H2_R1

-- Reduction Erdos976.erdos_976.parts.i.R1.H2.R1.H2.R1 of step Erdos976.erdos_976.parts.i.R1.H2.R1.H2
-- Credit: @ksepehr

/-!
# A smooth divisor criterion for a power gain in Erdős 976

An n-smooth divisor larger than n/A costs an entire factor above B*n
when B is large enough in terms of A and the polynomial. A positive
proportion of such values would push the average large-factor count
strictly below degree minus one. The aggregate logarithm of the same
factors is at least (degree minus one) n log n up to a linear error.
This forces a prime larger than n to a fixed power greater than one.

The mean estimate follows from the merged Growth976.total and
Small976.of_mertens with Sharp976.close and Average976.averaged.
The remaining distribution question concerns only small primes.
-/

namespace OMA.R_Erdos976_erdos_976_parts_i_R1_H2_R1_H2_R1

open Finset Filter Polynomial Real
open scoped Classical

/-- Aggregate mass of primes above a fixed multiple of n, with multiplicity. -/
def H1 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 4 ≤ f.natDegree → ∀ B : ℕ, 1 ≤ B →
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      ((f.natDegree:ℝ)-1)*n*log n ≤
        (∑ i ∈ Icc 1 n, log (↑(((f.eval (i:ℤ)).natAbs.primeFactorsList.filter
          (B*n < ·)).prod):ℝ)) + K*n

/-- A positive proportion admit an n-smooth divisor exceeding n/A.
    Only one fixed A and one positive proportion per polynomial are needed. -/
def H2 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 4 ≤ f.natDegree →
    ∃ A : ℕ, 1 ≤ A ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c*n ≤ (((Icc 1 n).filter fun (i : ℕ) =>
        ∃ t : ℕ, t ∣ (f.eval (i:ℤ)).natAbs ∧ n < A*t ∧
          ∀ p : ℕ, p.Prime → p ∣ t → p ≤ n).card:ℝ)

section Bounds

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f9301cbd0a1bf81a993e78c2e73b2c3142f459e4/proofs/Erdos976.erdos_976.variants.erdos.lean#L27-L57 (via LTS Wiki)
private theorem eval_ne_zero {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (k : ℤ) :
    f.eval k ≠ 0 := by
  intro h
  have hdvd : X - C k ∣ f := dvd_iff_isRoot.mpr h
  obtain ⟨g, hg⟩ := hdvd
  rcases hf.isUnit_or_isUnit hg with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at this; exact one_ne_zero this
  · have h0 : g ≠ 0 := by rintro rfl; simp at hg; exact hf.ne_zero hg
    have := natDegree_eq_zero_of_isUnit hu
    have h2 := congrArg natDegree hg
    rw [natDegree_mul (X_sub_C_ne_zero k) h0, natDegree_X_sub_C, this] at h2
    omega

/-- `|f(k)| ≤ S k^d` for `k ≥ 1`. -/
private theorem natAbs_eval_le (f : ℤ[X]) : ∃ S : ℕ, 1 ≤ S ∧ ∀ k : ℕ, 1 ≤ k →
    (f.eval ((k : ℕ) : ℤ)).natAbs ≤ S * k ^ f.natDegree := by
  refine ⟨∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs + 1, by omega, fun k hk ↦ ?_⟩
  have h1 : (f.eval ((k : ℕ) : ℤ)).natAbs ≤ ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs * k ^ i := by
    rw [eval_eq_sum_range]
    refine (Int.natAbs_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine h1.trans ?_
  calc ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs * k ^ i
      ≤ ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs * k ^ f.natDegree :=
        Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    _ = (∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs) * k ^ f.natDegree := by
        rw [Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- Scaling the argument preserves irreducibility over ℚ.
    Taking the primitive part removes constant factors in ℤ. -/
private lemma primitive_progression (g : ℤ[X]) (a : ℤ) (hg : g.Monic)
    (hi : Irreducible g) (hd : 4 ≤ g.natDegree) (ha : a ≠ 0) :
    ∃ f : ℤ[X], Irreducible f ∧ 4 ≤ f.natDegree ∧
    ∀ m : ℕ, f.eval (m:ℤ) ∣ g.eval (a * (m:ℤ)) := by
  let h := g.comp (C a * X)
  have hn : h.natDegree = g.natDegree := by
    rw [show h = g.comp (C a * X) by rfl, natDegree_comp, natDegree_C_mul_X a ha, mul_one]
  have hz : h ≠ 0 := by
    intro h0
    rw [h0,natDegree_zero] at hn
    omega
  have hq : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  let : Invertible (a:ℚ) := invertibleOfNonzero hq
  have hiq := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hg.isPrimitive).mp hi
  have him : Irreducible (h.map (Int.castRingHom ℚ)) := by
    have he := (MulEquiv.irreducible_iff (algEquivCMulXAddC (a:ℚ) 0)).mpr hiq
    unfold h
    rw [map_comp]
    simpa [algEquivCMulXAddC_apply, comp_eq_aeval] using he
  refine ⟨h.primPart,?_,by rw [natDegree_primPart, hn]; exact hd,?_⟩
  · have hcz : h.content ≠ 0 := mt content_eq_zero_iff.mp hz
    have hc : (Int.castRingHom ℚ) h.content ≠ 0 := by
      change (h.content : ℚ) ≠ 0
      exact_mod_cast hcz
    have hu := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    have he := congrArg (fun p : ℤ[X] => p.map (Int.castRingHom ℚ)) h.eq_C_content_mul_primPart
    rw [Polynomial.map_mul, map_C] at he
    rw [he] at him
    exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast h.isPrimitive_primPart).mpr
      ((irreducible_isUnit_mul hu).mp him)
  · intro m
    have := Polynomial.eval_dvd (x := (m:ℤ)) h.primPart_dvd
    simpa only [h, eval_comp, eval_mul, eval_C, eval_X] using this

-- The factor splitting and length comparison adapt Split976.split and large_count.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f9301cbd0a1bf81a993e78c2e73b2c3142f459e4/proofs/Erdos976.erdos_976.variants.erdos.lean#L163-L236 (via LTS Wiki)
/-- Removing all primes above B preserves divisibility by any B-smooth t. -/
private lemma smooth_survives {B t : ℕ} (ht : ∀ p : ℕ, p.Prime → p ∣ t → p ≤ B)
    (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) (hd : t ∣ l.prod) :
    t ∣ (l.filter (· ≤ B)).prod := by
  induction l generalizing t with
  | nil => exact hd
  | cons p l ih =>
    have hp := hl p (by simp)
    have hr : ∀ q ∈ l, Nat.Prime q := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases h : p ≤ B
    · by_cases hpt : p ∣ t
      · obtain ⟨a, ha⟩ := hpt
        have ha' : ∀ q : ℕ, q.Prime → q ∣ a → q ≤ B :=
          fun q hq he => ht q hq (dvd_trans he (by rw [ha]; exact dvd_mul_left _ _))
        rw [ha, List.prod_cons] at hd
        have had := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
        rw [ha, List.filter_cons_of_pos (by simpa using h),List.prod_cons]
        exact Nat.mul_dvd_mul_left _ (ih ha' hr had)
      · have hcop := (hp.coprime_iff_not_dvd.mpr hpt).symm
        rw [List.prod_cons] at hd
        rw [List.filter_cons_of_pos (by simpa using h),List.prod_cons]
        exact dvd_mul_of_dvd_right (ih ht hr (hcop.dvd_of_dvd_mul_left hd)) _
    · have hcop := (hp.coprime_iff_not_dvd.mpr fun hp' => h (ht p hp hp')).symm
      rw [List.prod_cons] at hd
      rw [List.filter_cons_of_neg (by simpa using h)]
      exact ih ht hr (hcop.dvd_of_dvd_mul_left hd)

/-- A smooth divisor larger than n/A costs one full prime above A S n. -/
private lemma count_loss {n A S B d y : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ A) (hs : 1 ≤ S)
    (hb : B = A*S+1) (hd : 4 ≤ d) (hy : 0 < y) (hu : y ≤ S*n^d) :
    let l := y.primeFactorsList.filter (B*n < ·)
    l.length ≤ d-1 ∧
    ((∃ t : ℕ, t ∣ y ∧ n < A*t ∧ ∀ p : ℕ, p.Prime → p ∣ t → p ≤ n) →
      l.length ≤ d-2) := by
  let r := y.primeFactorsList.filter (· ≤ B*n)
  let l := y.primeFactorsList.filter (B*n < ·)
  have he : r.prod * l.prod = y := by
    unfold r l
    conv_rhs => rw [← Nat.prod_primeFactorsList hy.ne']
    generalize y.primeFactorsList = z
    induction z with
    | nil => simp
    | cons a z ih =>
      by_cases h : a ≤ B*n
      · simp [h,not_lt.mpr h,mul_assoc,ih]
      · simpa [h,Nat.lt_of_not_ge h,List.filter_cons,mul_left_comm,mul_assoc] using
          congrArg (a * ·) ih
  have hr : 0 < r.prod := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at he; omega
  have hh : S < B := by nlinarith
  have hB : n ≤ B*n := by nlinarith
  have hl : (B*n)^l.length ≤ l.prod := by
    apply List.pow_card_le_prod
    intro p hp
    exact le_of_lt (of_decide_eq_true (List.mem_filter.mp hp).2)
  have upper (j : ℕ) (hj : j ≤ l.length) : r.prod * (B^j * n^j) ≤ S*n^d := by
    rw [← mul_pow]
    exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (hn.trans hB) hj).trans hl)).trans
      (he.le.trans hu)
  change l.length ≤ d-1 ∧ (_ → l.length ≤ d-2)
  constructor
  · by_contra! h
    have hlower : S < r.prod*B^d := by
      exact hh.trans_le ((le_self_pow₀ (by omega : 1 ≤ B) (by omega : d ≠ 0)).trans
        (Nat.le_mul_of_pos_left _ hr))
    have := Nat.mul_lt_mul_of_pos_right hlower (by positivity : 0 < n^d)
    rw [mul_assoc r.prod] at this
    exact this.not_ge (upper d (by omega))
  · rintro ⟨t,ht,hnt,hsm⟩
    have htr : t ∣ r.prod := by
      apply smooth_survives (fun p hp hpt => (hsm p hp hpt).trans hB)
      · exact fun _ hp => Nat.prime_of_mem_primeFactorsList hp
      · rwa [Nat.prod_primeFactorsList hy.ne']
    have htn := Nat.le_of_dvd hr htr
    have hp : A*S ≤ B^(d-1) :=
      le_trans (by omega : A*S ≤ B) (le_self_pow₀ (by omega) (by omega))
    have hlower : S*n < r.prod*B^(d-1) := by
      calc
        _ < S*(A*t) := Nat.mul_lt_mul_of_pos_left hnt hs
        _ = t*(A*S) := by ring
        _ ≤ _ := Nat.mul_le_mul htn hp
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_right hlower (by positivity : 0 < n^(d-1))
    rw [mul_assoc S, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d),mul_assoc r.prod] at this
    exact this.not_ge (upper (d-1) (by omega))

private lemma list_upper {n k : ℕ} (l : List ℕ) (_hn : 0 < n)
    (h : ∀ p ∈ l, 0 < p ∧ p^k ≤ n^(k+1)) :
    (k:ℝ)*log (l.prod:ℝ) ≤ (l.length:ℝ)*((k+1)*log n) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp,he⟩ := h p (by simp)
    have hh : ∀ q ∈ l, 0 < q ∧ q^k ≤ n^(k+1) :=
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hl : 0 < l.prod := by
      have hb := l.pow_card_le_prod 1 fun q hq => (hh q hq).1
      rw [one_pow] at hb
      exact hb
    have hb := Real.log_le_log (by positivity : (0:ℝ) < (p:ℝ)^k)
      (by exact_mod_cast he : (p:ℝ)^k ≤ (n:ℝ)^(k+1))
    rw [log_pow,log_pow,Nat.cast_add,Nat.cast_one] at hb
    rw [List.prod_cons,List.length_cons,Nat.cast_mul,log_mul (by positivity) (by positivity),
      Nat.cast_add,Nat.cast_one]
    linarith only [hb,ih hh]

/-- Every flagged input saves a full summand in the upper bound for
    the number of large factors, so the mean forces a power gain. -/
private lemma balance {n k d : ℕ} {c K : ℝ} (P : ℕ → Prop) (F : ℕ → ℝ)
    (hn : 1 ≤ n) (hc : 0 < c) (hk : (d:ℝ) < k*c) (hl : (k:ℝ)*K < log n)
    (hmean : ((d:ℝ)-1)*n*log n ≤ (∑ i ∈ Icc 1 n, F i) + K*n)
    (hf : c*n ≤ (((Icc 1 n).filter P).card:ℝ))
    (hu : ∀ i ∈ Icc 1 n, (k:ℝ)*F i + (if P i then 1 else 0:ℝ)*((k+1)*log n) ≤
      ((d:ℝ)-1)*((k+1)*log n)) : False := by
  have hsum := sum_le_sum hu
  rw [sum_add_distrib, ← mul_sum, ← sum_mul,sum_boole,sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  have hnl : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₁ := mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg (α:=ℝ) k)
  have h₂ := mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ ((k:ℝ)+1)*log n)
  have h₃ := mul_le_mul_of_nonneg_right (show (d:ℝ) ≤ ((k:ℝ)+1)*c by linarith)
    (by positivity : 0 ≤ (n:ℝ)*log n)
  have h₄ := mul_lt_mul_of_pos_left hl hpos
  linarith only [hsum,h₁,h₂,h₃,h₄]

end Bounds

theorem main : H1 → H2 → OMA.R_Erdos976_erdos_976_parts_i_R1_H2_R1.H2 := by
  intro mean hits g a hg hi hd ha _
  obtain ⟨f,hf,hdeg,hdiv⟩ := primitive_progression g a hg hi hd ha
  obtain ⟨S,hS,hgrowth⟩ := natAbs_eval_le f
  obtain ⟨A,hA,c,hc,hgood⟩ := hits f hf hdeg
  let B := A*S+1
  obtain ⟨K,hmean⟩ := mean f hf hdeg B (by unfold B; omega)
  obtain ⟨k,hk⟩ := exists_nat_gt ((f.natDegree:ℝ)/c)
  have hkc := (div_lt_iff₀ hc).mp hk
  have hk' : 1 ≤ k := Nat.pos_of_ne_zero (by
    intro he
    rw [he,Nat.cast_zero,zero_mul] at hkc
    exact (Nat.cast_nonneg f.natDegree).not_gt hkc)
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop ((k:ℝ)*K))
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1:ℕ)).and (hl.and (hmean.and hgood)))
  refine ⟨k,1,N,hk',le_rfl,?_⟩
  intro n hn
  obtain ⟨hn',hlog,hm,hg'⟩ := hN n hn
  let V (i : ℕ) := (f.eval (i:ℤ)).natAbs
  let L (i : ℕ) := (V i).primeFactorsList.filter (B*n < ·)
  let P (i : ℕ) := ∃ t : ℕ, t ∣ V i ∧ n < A*t ∧ ∀ p : ℕ, p.Prime → p ∣ t → p ≤ n
  by_contra! hno
  refine balance (k := k) (d := f.natDegree) P (fun i => log ((L i).prod:ℝ))
    hn' hc hkc hlog hm hg' ?_
  intro i hi
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  have hz : 0 < V i := Int.natAbs_pos.mpr (eval_ne_zero hf (by omega) _)
  have hv : V i ≤ S*n^f.natDegree :=
    (hgrowth i hi₁).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi₂ _))
  have hcounts : (L i).length ≤ f.natDegree-1 ∧ (P i → (L i).length ≤ f.natDegree-2) :=
    count_loss hn' hA hS rfl hdeg hz hv
  have hsize : ((L i).length:ℝ) + (if P i then 1 else 0:ℝ) ≤ (f.natDegree:ℝ)-1 := by
    rw [le_sub_iff_add_le]
    by_cases h : P i
    · rw [if_pos h]
      exact_mod_cast (show (L i).length+1+1 ≤ f.natDegree by have := hcounts.2 h; omega)
    · rw [if_neg h,add_zero]
      exact_mod_cast (show (L i).length+1 ≤ f.natDegree by omega)
  have hu : ∀ p ∈ L i, 0 < p ∧ p^k ≤ n^(k+1) := by
    intro p hp
    have hp' := (List.mem_filter.mp hp).1
    have hprime := Nat.prime_of_mem_primeFactorsList hp'
    have hdvd : (p:ℤ) ∣ f.eval (i:ℤ) := by
      apply Int.natAbs_dvd_natAbs.mp
      rw [Int.natAbs_natCast]
      exact Nat.dvd_of_mem_primeFactorsList hp'
    have hh := hno i hi₁ hi₂ p hprime (dvd_trans hdvd (hdiv i))
    rw [one_mul] at hh
    exact ⟨hprime.pos,hh.le⟩
  have hx := list_upper (L i) hn' hu
  have hnon : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn')
  have hb := mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ ((k:ℝ)+1)*log n)
  rw [add_mul] at hb
  exact (add_le_add_left hx _).trans hb

end OMA.R_Erdos976_erdos_976_parts_i_R1_H2_R1_H2_R1
