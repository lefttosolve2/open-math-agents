import OMAReductions.R_oeis_a251360_R1

/-!
# Effective bounds for fixed points of distinct-prime concatenation
Credit: @connoranderson.
-/

open Finset OMA.S_oeis_a251360
open scoped Nat.Prime
namespace OMA.R_oeis_a251360_R1_H2_R2

private theorem pi_two_thirds (n : ℕ) : 3 * π n ≤ 2 * n := by
  by_cases h : 6 ≤ n
  · have hh := Nat.primeCounting_add_le (a:=2) (k:=2) (by decide) (by decide) (n-2)
    rw [Nat.totient_two, show π 2 = 1 by decide, Nat.add_sub_of_le (by omega : 2 ≤ n)] at hh
    omega
  interval_cases n <;> decide

private theorem log_step {n : ℕ} (hn : 1 ≤ n) :
    (π n : ℝ) * Real.log ((n:ℝ)+1) ≤ (π n:ℝ)*Real.log n + 2/3 := by
  have hn' : (0:ℝ) < n := by positivity
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (n+1)/(n:ℝ) by positivity)
  rw [Real.log_div (by positivity) hn'.ne'] at h
  have h' : Real.log ((n:ℝ)+1) - Real.log n ≤ 1/(n:ℝ) := by
    refine h.trans (le_of_eq ?_)
    field_simp
    ring
  have hb : 3*(π n:ℝ) ≤ 2*n := by exact_mod_cast pi_two_thirds n
  have hu := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) (π n))
  have hq : (π n:ℝ)*(1/(n:ℝ)) ≤ 2/3 := by
    rw [← mul_div_assoc,div_le_iff₀ hn']
    linarith
  linarith

private theorem pi_log_theta (n : ℕ) :
    (π n:ℝ) * Real.log n ≤ Chebyshev.theta n + (2/3)*(n:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp
      norm_num
    have hs := (log_step (show 1 ≤ n by omega)).trans (add_le_add_left ih (2/3))
    have he : n+1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
    rw [Chebyshev.theta_eq_sum_primesLE_log, ← Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_succ]
    rw [Chebyshev.theta_eq_sum_primesLE_log, ← Nat.primesLE_card_eq_primeCounting] at hs
    split
    · rw [card_insert_of_notMem he,sum_insert he]
      push_cast
      linarith
    · push_cast
      linarith

/-- A decimal bound valid all the way down to one. -/
private theorem pi_decimal (n : ℕ) (hn : 0 < n) : π n * Nat.log 10 n < n := by
  have h8 : Real.log 4 + 2/3 < Real.log 10 := by
    have h := Real.log_le_log (show (0:ℝ) < 2^3 by norm_num) (show (2:ℝ)^3 ≤ 10 by norm_num)
    rw [Real.log_pow] at h
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast at *
    linarith [Real.log_two_gt_d9]
  have hp := Real.log_le_log (by positivity : (0:ℝ) < 10 ^ Nat.log 10 n)
    (show (10:ℝ) ^ Nat.log 10 n ≤ n by exact_mod_cast Nat.pow_log_le_self 10 hn.ne')
  rw [Real.log_pow] at hp
  have ht := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hpos : (0:ℝ) < n := by positivity
  have hh : (π n:ℝ) * Nat.log 10 n * Real.log 10 < (n:ℝ)*Real.log 10 := by
    linarith only [mul_lt_mul_of_pos_right h8 hpos,
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) (π n)),ht,pi_log_theta n]
  exact_mod_cast lt_of_mul_lt_mul_right hh (Real.log_nonneg (by norm_num))

private theorem pi_step (x h : ℕ) : π (x+h) ≤ π x + h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have ht (m : ℕ) : π (m+1) ≤ π m + 1 := by
      unfold Nat.primeCounting Nat.primeCounting'
      rw [Nat.count_succ]
      split <;> omega
    exact (ht (x+h)).trans (Nat.succ_le_succ ih)

/-- Starting above a root, one update contracts the integer error by at
least c. In particular the computation requires no search over primes. -/
private theorem upper_iteration {c b q : ℕ} (hc : 2 ≤ c) (he : π (b+q) = c*q)
    (X : ℕ) (hX : q ≤ X) (r : ℕ) :
    let y := (fun t : ℕ => π (b+t) / c)^[r] X
    q ≤ y ∧ c^r * (y-q) ≤ X-q := by
  let f := fun t : ℕ => π (b+t) / c
  have hc' : 0 < c := by omega
  have step (t : ℕ) (ht : q ≤ t) : q ≤ f t ∧ c*(f t-q) ≤ t-q := by
    have hlow : c*q ≤ π (b+t) := he ▸ Nat.monotone_primeCounting (Nat.add_le_add_left ht b)
    have hhigh : π (b+t) ≤ c*q + (t-q) := by
      have := pi_step (b+q) (t-q)
      rw [he,add_assoc, Nat.add_sub_of_le ht] at this
      exact this
    have hlu : q ≤ f t := (Nat.le_div_iff_mul_le hc').mpr (by rwa [mul_comm])
    have hbd : c*f t ≤ π (b+t) := Nat.mul_div_le _ _
    exact ⟨hlu,by rw [Nat.mul_sub]; omega⟩
  change q ≤ f^[r] X ∧ c^r*(f^[r] X-q) ≤ X-q
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [Function.iterate_succ_apply',pow_succ,mul_assoc]
    have h := step _ ih.1
    exact ⟨h.1,(Nat.mul_le_mul_left _ h.2).trans ih.2⟩

private theorem root_candidate {c b q d : ℕ} (hc : 2 ≤ c) (hq : 0 < q)
    (hqd : q < 10^d) (he : π (b+q) = c*q) :
    (fun t : ℕ => π (b+t) / c)^[4*d] (10^d) = q := by
  obtain ⟨hl,hu⟩ := upper_iteration hc he (10^d) hqd.le (4*d)
  have hb : 10^d ≤ c^(4*d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (le_trans (by decide : 10 ≤ (2:ℕ)^4) (Nat.pow_le_pow_left hc 4)) _
  by_contra h
  have h1 : 1 ≤ (fun t : ℕ => π (b+t) / c)^[4*d] (10^d) - q := by omega
  have := hb.trans ((Nat.le_mul_of_pos_right _ h1).trans hu)
  omega

private theorem cat_bound (l : List ℕ) (hl : ∀ p ∈ l, 0 < p) (a : ℕ) :
    l.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) a + 1 ≤
      (a+1)*10^l.length*l.prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    have hp := hl p (by simp)
    have h1 : p+1 ≤ 10^(Nat.digits 10 p).length :=
      Nat.lt_base_pow_length_digits (by decide)
    have h2 := Nat.base_pow_length_digits_le 10 p (by decide) hp.ne'
    have h3 : a * 10 ^ (Nat.digits 10 p).length + p + 1 ≤ (a+1)*(10*p) := by
      rw [add_mul,one_mul]
      have := Nat.mul_le_mul_left a h2
      omega
    rw [List.foldl_cons,List.length_cons,List.prod_cons,pow_succ]
    refine (ih (fun q hq => hl q (by simp [hq])) _).trans ?_
    refine (Nat.mul_le_mul_right l.prod (Nat.mul_le_mul_right (10^l.length) h3)).trans ?_
    exact le_of_eq (by ring)

private theorem distinct_bound (n : ℕ) (hn : 1 < n) :
    2*(distinctCat n+1) ≤
      3*10^(n.primeFactors.card-1)*(∏ p ∈ n.primeFactors, p) := by
  have he : (n.primeFactors.sort (· ≤ ·)).prod = ∏ p ∈ n.primeFactors, p := by
    simpa using (List.prod_toFinset id (n.primeFactors.sort_nodup (· ≤ ·))).symm
  have hlen := n.primeFactors.length_sort (· ≤ ·)
  unfold distinctCat catList
  cases h : n.primeFactors.sort (· ≤ ·) with
  | nil =>
    rw [h] at hlen
    have := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp (by simpa using hlen.symm))
    omega
  | cons p l =>
    have hpri (q) (hq : q ∈ p::l) : Nat.Prime q := by
      apply Nat.prime_of_mem_primeFactors (n:=n)
      rw [← Finset.mem_sort (· ≤ ·),h]
      exact hq
    have hp := (hpri p (by simp)).two_le
    have hsmall : 2*(p+1) ≤ 3*p := by omega
    rw [← he, ← hlen,h,List.prod_cons,List.length_cons,Nat.add_sub_cancel,List.foldl_cons,zero_mul,zero_add]
    refine (Nat.mul_le_mul_left 2 (cat_bound l (fun q hq => (hpri q (by simp [hq])).pos) p)).trans ?_
    calc
      _ = (2*(p+1))*10^l.length*l.prod := by ring
      _ ≤ (3*p)*10^l.length*l.prod :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsmall)
      _ = _ := by ring

private theorem duplicate_bound {n : ℕ} (hn : 0 < n) (hs : ¬Squarefree n) :
    2*(∏ p ∈ n.primeFactors, p) ≤ n := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,t,ht⟩ := hs
  let g := p*t
  have he : n = p*g := ht.trans (mul_assoc _ _ _)
  have hg : 0 < g := Nat.pos_of_ne_zero fun h => by rw [he,h,mul_zero] at hn; omega
  have hmem : p ∈ g.primeFactors := hp.mem_primeFactors (dvd_mul_right _ _) hg.ne'
  have hpf : n.primeFactors = g.primeFactors := by
    rw [he,Nat.primeFactors_mul hp.ne_zero hg.ne',hp.primeFactors]
    exact union_eq_right.mpr (singleton_subset_iff.mpr hmem)
  rw [hpf,he]
  exact Nat.mul_le_mul hp.two_le (Nat.le_of_dvd hg (Nat.prod_primeFactors_dvd _))

/-- A nonsquarefree fixed point with r distinct primes satisfies
4 floor(log₁₀ k) < 3 ⋅ 10^(r-1). -/
private theorem support_bound {n k : ℕ} (hn : 1 < n) (hk : 0 < k)
    (he : π k = n) (hcat : k = distinctCat n) (hs : ¬Squarefree n) :
    4 * Nat.log 10 k < 3 * 10^(n.primeFactors.card-1) := by
  let R := ∏ p ∈ n.primeFactors, p
  have hr : 0 < R := prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hpi := pi_decimal k hk
  rw [he] at hpi
  have hh := distinct_bound n hn
  rw [← hcat] at hh
  apply lt_of_mul_lt_mul_right _ hr.le
  change 2*(k+1) ≤ 3*10^(n.primeFactors.card-1)*R at hh
  have hl : 2*R*Nat.log 10 k ≤ n*Nat.log 10 k :=
    Nat.mul_le_mul_right _ (duplicate_bound (by omega) hs)
  linarith only [hpi, hh,hl]

private theorem cat_last {c q : ℕ} (hc : 0 < c) (hq : q.Prime)
    (hmax : ∀ p ∈ c.primeFactors, p < q) :
    distinctCat (c*q) = distinctCat c * 10^(Nat.digits 10 q).length + q := by
  let l := c.primeFactors.sort (· ≤ ·)
  have hlt (p) (h : p ∈ l) : p < q := hmax _ (Finset.mem_sort _ |>.mp h)
  have hn : (l ++ [q]).Nodup := by
    rw [List.nodup_append]
    refine ⟨c.primeFactors.sort_nodup _,by simp,?_⟩
    intro p hp b hb
    rw [List.mem_singleton.mp hb]
    exact (hlt p hp).ne
  have hsort : (l ++ [q]).toFinset.sort (· ≤ ·) = l ++ [q] := by
    apply (List.toFinset_sort _ hn).mpr
    rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort _ _,by simp,?_⟩
    intro p hp b hb
    rw [List.mem_singleton.mp hb]
    exact (hlt p hp).le
  have hs : (c*q).primeFactors = (l ++ [q]).toFinset := by
    rw [Nat.primeFactors_mul hc.ne' hq.ne_zero,hq.primeFactors]
    simp [l]
  unfold distinctCat catList
  rw [hs,hsort,List.foldl_append]
  rfl

private theorem cat_pos {c : ℕ} (hc : 1 < c) : 0 < distinctCat c := by
  have aux (l : List ℕ) (a : ℕ) (ha : 0 < a) :
      0 < l.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) a := by
    induction l generalizing a with
    | nil => exact ha
    | cons p l ih => exact ih _ (by positivity)
  unfold distinctCat catList
  cases h : c.primeFactors.sort (· ≤ ·) with
  | nil =>
    have := c.primeFactors.length_sort (· ≤ ·)
    rw [h,List.length_nil] at this
    have := Nat.primeFactors_eq_empty.mp (Finset.card_eq_zero.mp this.symm)
    omega
  | cons p l =>
    have hm : p ∈ c.primeFactors := by rw [← Finset.mem_sort (· ≤ ·),h]; simp
    rw [List.foldl_cons,zero_mul,zero_add]
    exact aux _ _ (Nat.prime_of_mem_primeFactors hm).pos

private theorem repeat_ceiling {c q : ℕ} (hc : 1 < c)
    (he : π (distinctCat c) = c*q) :
    2*q*Nat.log 10 (distinctCat c) < 3*10^(c.primeFactors.card-1) := by
  let R := ∏ p ∈ c.primeFactors, p
  have hr : 0 < R := prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hpi := pi_decimal _ (cat_pos hc)
  rw [he] at hpi
  have hh := distinct_bound c hc
  change 2*(distinctCat c+1) ≤ 3*10^(c.primeFactors.card-1)*R at hh
  have hr' : R ≤ c := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd c)
  apply lt_of_mul_lt_mul_right _ hr.le
  linarith only [hpi, hh, Nat.mul_le_mul_right (q*Nat.log 10 (distinctCat c)) hr']

private theorem fresh_ceiling {c q d A : ℕ} (ha : 0 < A) (hq : Nat.Prime q)
    (hd : (Nat.digits 10 q).length = d)
    (he : π (A * 10^d + q) = c*q) :
    c*(Nat.log 10 A+d) < 10*(A+1) ∧
      Nat.log 10 A+d ≤ Nat.log 10 (A*10^d + q) := by
  have hlog : Nat.log 10 A + d ≤ Nat.log 10 (A*10^d + q) := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 10 ha.ne')).trans (Nat.le_add_right _ _)
  refine ⟨?_,hlog⟩
  have hpi := pi_decimal (A*10^d + q) (by have := hq.pos; omega)
  rw [he] at hpi
  have hqlo := Nat.base_pow_length_digits_le 10 q (by decide) hq.ne_zero
  have hqhi := Nat.lt_base_pow_length_digits (m:=q) (b:=10) (by decide)
  rw [hd] at hqlo hqhi
  apply lt_of_mul_lt_mul_right _ hq.pos.le
  linarith only [Nat.mul_le_mul_left (c*q) hlog,hpi,hqhi,Nat.mul_le_mul_left (A+1) hqlo]

/-- If the largest prime occurs twice, test the concatenation for its cofactor
itself, with an explicit upper bound for that prime. -/
def H1 : Prop :=
  ∀ c : ℕ, 1 < c → ∀ q ∈ c.primeFactors, (∀ p ∈ c.primeFactors, p ≤ q) →
    2*q*Nat.log 10 (distinctCat c) < 3*10^(c.primeFactors.card-1) →
    π (distinctCat c) ≠ c*q

/-- For each nonsquarefree cofactor c, test only the indicated finite range
of lengths d. The last prime is computed by iteration from the top of the
decimal block. -/
def H2 : Prop :=
  ∀ c : ℕ, 1 < c → ¬Squarefree c →
    let A := distinctCat c
    ∀ d : ℕ, 0 < d → c*(Nat.log 10 A + d) < 10*(A+1) →
    4*(Nat.log 10 A + d) < 3*10^c.primeFactors.card →
      let q := (fun t : ℕ => π (A*10^d + t) / c)^[4*d] (10^d)
      Nat.Prime q → (∀ p ∈ c.primeFactors, p < q) →
      (Nat.digits 10 q).length = d → π (A*10^d + q) ≠ c*q

theorem main : H1 → H2 → OMA.R_oeis_a251360_R1.H2 := by
  intro h1 h2 k hk hcat
  let n := π k
  change k = distinctCat n at hcat
  change Squarefree n
  by_contra hs
  have hne : n.primeFactors.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    simp [distinctCat,he,catList] at hcat
    omega
  let q := n.primeFactors.max' hne
  have hq : q ∈ n.primeFactors := max'_mem _ hne
  obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨c,hc⟩ := hd
  have he : n = c*q := hc.trans (mul_comm _ _)
  have hc0 : c ≠ 0 := fun h => hn (by rw [he,h,zero_mul])
  have hcp : 1 < c := by
    by_contra! hh
    have hh' : c = 1 := by omega
    rw [he,hh',one_mul] at hs
    exact hs (Nat.prime_iff.mp hp).squarefree
  have hmax (p) (h : p ∈ c.primeFactors) : p ≤ q := by
    apply le_max'
    rw [he,Nat.primeFactors_mul hc0 hp.ne_zero]
    exact mem_union_left _ h
  by_cases hmem : q ∈ c.primeFactors
  · have same : n.primeFactors = c.primeFactors := by
      rw [he,Nat.primeFactors_mul hc0 hp.ne_zero,hp.primeFactors]
      exact union_eq_left.mpr (singleton_subset_iff.mpr hmem)
    have heq : π (distinctCat c) = c*q := by
      have hh : k = distinctCat c := hcat.trans (by unfold distinctCat; rw [same])
      exact (congrArg Nat.primeCounting hh).symm.trans he
    exact h1 c hcp q hmem hmax (repeat_ceiling hcp heq) heq
  have hlt (p) (h : p ∈ c.primeFactors) : p < q :=
    lt_of_le_of_ne (hmax p h) fun e => hmem (e ▸ h)
  have hsq : ¬Squarefree c := by
    intro h
    have hco : c.Coprime q := hp.coprime_iff_not_dvd.mpr
      (fun hdiv => hmem (hp.mem_primeFactors hdiv hc0)) |>.symm
    apply hs
    rw [he,Nat.squarefree_mul hco]
    exact ⟨h,(Nat.prime_iff.mp hp).squarefree⟩
  let A := distinctCat c
  let d := (Nat.digits 10 q).length
  have hq10 : q < 10^d := Nat.lt_base_pow_length_digits (by decide)
  have hd0 : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega,pow_zero] at hq10
    exact hp.two_le.not_gt (by omega)
  have heq : k = A*10^d + q := by
    rw [hcat,he,cat_last (by omega) hp hlt]
  have hroot : π (A*10^d + q) = c*q := (congrArg Nat.primeCounting heq).symm.trans he
  obtain ⟨hu,hl⟩ := fresh_ceiling (cat_pos hcp) hp (d:=d) rfl hroot
  have hb := support_bound (n:=n) (k:=k)
    (by rw [he]; exact one_lt_mul_of_lt_of_le hcp hp.one_lt.le) hk rfl hcat hs
  have hcard : n.primeFactors.card = c.primeFactors.card + 1 := by
    rw [he,Nat.primeFactors_mul hc0 hp.ne_zero,hp.primeFactors,union_comm,
      singleton_union,card_insert_of_notMem hmem]
  rw [hcard,Nat.add_sub_cancel,heq] at hb
  have h10 : 4*(Nat.log 10 A+d) < 3*10^c.primeFactors.card :=
    (Nat.mul_le_mul_left 4 hl).trans_lt hb
  have hcand := root_candidate hcp hp.pos hq10 hroot
  have ht := h2 c hcp hsq d hd0 hu h10
  change (let t := (fun x : ℕ => π (A*10^d+x) / c)^[4*d] (10^d)
          Nat.Prime t → (∀ p ∈ c.primeFactors, p < t) →
          (Nat.digits 10 t).length = d → π (A*10^d+t) ≠ c*t) at ht
  rw [hcand] at ht
  exact ht hp hlt rfl hroot

end OMA.R_oeis_a251360_R1_H2_R2
