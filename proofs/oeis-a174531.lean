import OMAStatements.S_oeis_a174531

namespace SC
open Polynomial Finset OMA.S_oeis_a174531
variable {R : Type*} [CommRing R]

noncomputable def zs : R[X] →+* R[X] := compRingHom (X + 1)
@[simp] lemma sX : zs (X : R[X]) = X + 1 := by simp [zs]
@[simp] lemma sC (r : R) : zs (C r) = C r := by simp [zs]

noncomputable def ri (R : Type*) [CommRing R] (k : ℕ) : R[X] :=
  ∏ i ∈ range k, (X + (i : R[X]) + 1)

lemma ris (k : ℕ) : ri R (k + 1) = (X + (k : R[X]) + 1) * ri R k := by
  simp [ri, prod_range_succ, mul_comm]

lemma rish (k : ℕ) : ri R (k + 1) = (X + 1) * zs (ri R k) := by
  rw [ri, prod_range_succ', mul_comm]
  simp only [ri, map_prod, map_add, sX, map_natCast, map_one, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero, add_zero]
  congr 1
  exact prod_congr rfl fun _ _ => by ring

noncomputable def zp (R : Type*) [CommRing R] : ℕ → R[X]
  | 0 => 1
  | k + 1 => (X + 2 * (k : R[X]) + 3) * zs (zp R k) + ri R (k + 1)

noncomputable def zo (R : Type*) [CommRing R] (k : ℕ) : R[X] :=
  2 * (X + 2 * (k : R[X]) + 2) * zp R k + X * ri R k

lemma ei (k : ℕ) :
    2 * (X + 2 * (k : R[X]) + 2) * zp R k -
      (2 * X + 2 * (k : R[X]) + 3) * zs (zp R k) = ((k : R[X]) + 1) * ri R k := by
  induction k with
  | zero => simp [zp, ri]; ring
  | succ k ih =>
    have hh := congrArg zs ih
    simp only [map_sub, map_mul, map_add, sX, map_natCast, map_one, map_ofNat] at hh
    have hq : zs (ri R (k + 1)) = (X + (k : R[X]) + 2) * zs (ri R k) := by
      rw [ris]; simp only [map_mul, map_add, sX, map_natCast, map_one]; ring
    simp only [zp, Nat.cast_succ, map_add, map_mul, sX, map_natCast, map_ofNat]
    rw [hq, rish]
    linear_combination (X + 2 * (k : R[X]) + 4) * hh

lemma osf (k : ℕ) : zo R k = (2 * X + 2 * (k : R[X]) + 3) * zs (zp R k) + ri R (k + 1) := by
  rw [zo, ris]
  linear_combination ei (R := R) k

lemma sof (k : ℕ) : zs (zo R k) = 2 * (X + 2 * (k : R[X]) + 3) * zs (zp R k) + ri R (k + 1) := by
  rw [zo, rish]
  simp only [map_add, map_mul, sX, map_natCast, map_ofNat]
  ring

lemma ci (k : ℕ) : zo R k - zp R (k+1) = X * zs (zp R k) := by
  rw [osf, zp]; ring

lemma di (k : ℕ) : zs (zo R k) - zo R k = (2 * (k : R[X]) + 3) * zs (zp R k) := by
  rw [sof, osf]; ring

lemma pm (k : ℕ) : (∏ i ∈ Icc 1 k, (X + C (i : ℚ))) = ri ℚ k := by
  induction k with
  | zero => simp [ri]
  | succ k ih =>
    rw [prod_Icc_succ_top (by omega), ris, ih, mul_comm]
    simp only [Nat.cast_succ, map_add, C_eq_natCast, C_1]
    ring

lemma hcn : (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1 := by
  rw [← C_ofNat, ← map_mul]; norm_num

lemma qcn : (4 : ℚ[X]) * C (1 / 4 : ℚ) = 1 := by
  rw [← C_ofNat, ← map_mul]; norm_num

lemma e2o (k : ℕ) : step (2 * k + 2) (zp ℚ k) = zo ℚ k := by
  rw [step, if_pos ⟨k+1, by omega⟩, show (2 * k + 2) / 2 - 1 = k by omega, pm, zo]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, map_natCast, map_add, map_mul,
    map_ofNat]
  change (X + (2 * (k : ℚ[X]) + 2)) * zp ℚ k +
      C (1 / 2 : ℚ) * (2 * X + (2 * (k : ℚ[X]) + 2 + 1)) * zs (zp ℚ k) +
      C (1 / 4 : ℚ) * (4 * X + (2 * (k : ℚ[X]) + 2)) * ri ℚ k = _
  apply mul_left_cancel₀ (show (4 : ℚ[X]) ≠ 0 by norm_num)
  linear_combination -2 * ei (R := ℚ) k +
      2 * (2 * X + 2 * (k : ℚ[X]) + 3) * zs (zp ℚ k) * hcn +
      (4 * X + 2 * (k : ℚ[X]) + 2) * ri ℚ k * qcn

lemma o2e (k : ℕ) : step (2 * k + 3) (zo ℚ k) = zp ℚ (k+1) := by
  rw [step, if_neg (by rw [Nat.even_iff]; omega), show (2 * k + 3 - 1) / 2 = k+1 by omega, pm]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, map_natCast, map_add, map_mul,
    map_ofNat]
  let n : ℚ[X] := 2 * (k : ℚ[X]) + 3
  change ((X+n) * zo ℚ k + C (1/2 : ℚ) * (2*X+n) * zs (zo ℚ k) +
    C (1/2 : ℚ) * (4*X+n) * ri ℚ (k+1)) / (2*(2*X+n)) = _
  have yu : (2 : ℚ[X]) * (2 * X+n) ≠ 0 := by
    refine mul_ne_zero (by norm_num) fun hz => ?_
    have hc := congrArg (coeff · 1) hz
    simp [n] at hc
  rw [← mul_div_cancel_right₀ (zp ℚ (k+1)) yu]
  congr 1
  rw [sof, osf, zp]
  dsimp [n]
  linear_combination ((X+(2*(k : ℚ[X])+3))*(2*X+(2*(k : ℚ[X])+3))*zs (zp ℚ k)
      + (3*X+(2*(k : ℚ[X])+3))*ri ℚ (k+1)) * hcn

lemma emt (k : ℕ) : P (2*k+2) = zp ℚ k ∧ P (2*k+3) = zo ℚ k := by
  have on (n : ℕ) (hn : 2 ≤ n) : P (n+1) = step n (P n) := by rw [P, if_neg (by omega)]
  induction k with
  | zero =>
    have h : P 2 = zp ℚ 0 := by simp [P, zp]
    exact ⟨h, (on 2 (by omega)).trans (by rw [h]; exact e2o 0)⟩
  | succ k ih =>
    have he : P (2*(k+1)+2) = zp ℚ (k+1) := by
      rw [show 2*(k+1)+2 = (2*k+3)+1 by omega, on _ (by omega), ih.2, o2e]
    exact ⟨he, by rw [show 2*(k+1)+3 = (2*(k+1)+2)+1 by omega, on _ (by omega), he, e2o]⟩

lemma es (f : R[X]) (x : R) : (zs f).eval x = f.eval (x + 1) := by simp [zs, eval_comp]

lemma rpe (f g : ℚ[X]) (d : ℕ) (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d)
    (h : ∀ n < d+1, f.eval (n : ℚ) = g.eval (n : ℚ)) : f = g :=
  eq_of_natDegree_lt_card_of_eval_eq f g (ι := Fin (d+1)) (f := fun i => ((i : ℕ) : ℚ))
    ((Nat.cast_injective (R := ℚ)).comp Fin.val_injective) (fun i => h i i.2)
    (by simpa using Nat.lt_succ_of_le (max_le hf hg))

lemma rpe0 (f g : ℚ[X]) (h : ∀ n : ℕ, f.eval (n : ℚ) = g.eval (n : ℚ)) : f = g :=
  rpe f g _ (le_max_left _ _) (le_max_right _ _) fun n _ => h n

noncomputable def cP (k : ℕ) : ℚ[X] := C ((k.factorial : ℚ)⁻¹) * descPochhammer ℚ k

lemma cnd (k : ℕ) : (cP k).natDegree ≤ k :=
  natDegree_mul_le.trans (by simp [descPochhammer_natDegree])

@[simp] lemma ce (k m : ℕ) : (cP k).eval (m : ℚ) = (m.choose k : ℚ) := by
  simp [cP, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorial_ne_zero]

lemma cfd (k : ℕ) : zs (cP (k+1)) - cP (k+1) = cP k := by
  apply rpe0
  intro m
  simp only [eval_sub, es, ← Nat.cast_succ, ce, Nat.choose_succ_succ']
  push_cast
  ring

noncomputable def nc (f : ℚ[X]) (j : ℕ) : ℚ :=
  ((fwdDiff (1 : ℕ))^[j] (fun k : ℕ => f.eval (k : ℚ))) 0

lemma nd (f : ℚ[X]) {d : ℕ} (h : f.natDegree ≤ d) :
    f = ∑ j ∈ range (d+1), C (nc f j) * cP j := by
  have hg : (∑ j ∈ range (d+1), C (nc f j) * cP j).natDegree ≤ d :=
    natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_C_mul_le _ _).trans ((cnd j).trans (by simpa using mem_range.mp hj))
  refine rpe f _ d h hg fun m hm => ?_
  have hs : f.eval (m : ℚ) = ∑ j ∈ range (m+1), (m.choose j : ℚ) * nc f j := by
    simpa [nc] using shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun k : ℕ => f.eval (k : ℚ)) m 0
  rw [hs, eval_finsetSum, ← sum_subset (range_subset_range.2 (by omega : m+1 ≤ d+1))]
  · simp [mul_comm]
  · intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (by simpa using hj : m < j)]

lemma inw (f : ℚ[X]) (hf : ∀ n : ℕ, ∃ z : ℤ, f.eval (n : ℚ) = (z : ℚ)) (j : ℕ) :
    ∃ z : ℤ, nc f j = (z : ℚ) := by
  choose z hz using hf
  refine ⟨∑ k ∈ range (j+1), ((-1 : ℤ) ^ (j-k) * j.choose k) * z k, ?_⟩
  rw [nc, fwdDiff_iter_eq_sum_shift]
  simp [hz, zsmul_eq_mul]

lemma ad (f : ℚ[X]) {d : ℕ} (h : f.natDegree ≤ d) :
    ∃ g : ℚ[X], g.natDegree ≤ d+1 ∧ zs g - g = f :=
  ⟨∑ j ∈ range (d+1), C (nc f j) * cP (j+1),
    natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_C_mul_le _ _).trans ((cnd _).trans (by simpa using mem_range.mp hj)),
    by simp only [map_sum, map_mul, sC, ← sum_sub_distrib, ← mul_sub, cfd]; exact (nd f h).symm⟩

lemma ia (v : ℕ → ℚ) (f : ℚ[X]) {d : ℕ}
    (h : f.natDegree ≤ d) (hv : ∀ k, v (k+1)-v k = f.eval (k : ℚ)) :
    ∃ g : ℚ[X], g.natDegree ≤ d+1 ∧ ∀ k : ℕ, g.eval (k : ℚ) = v k := by
  obtain ⟨g, yv, hg⟩ := ad f h
  refine ⟨g + C (v 0 - g.eval 0), (natDegree_add_le _ _).trans (by simp [yv]), fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hd := congrArg (eval (k : ℚ)) hg
    simp only [eval_sub, es] at hd
    simp only [eval_add, eval_C, Nat.cast_succ] at ih ⊢
    linarith [hv k]

lemma sdeg (p : R[X]) : (zs p).natDegree = p.natDegree := by
  simpa [zs, taylor_apply] using natDegree_taylor p (1 : R)

lemma stp (p : R[X]) {k : ℕ} (hk : p.natDegree ≤ k) : (zs p).coeff k = p.coeff k := by
  rcases lt_or_eq_of_le hk with h | rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa [sdeg] using h), coeff_eq_zero_of_natDegree_lt h]
  · simpa [zs, taylor_apply] using coeff_taylor_natDegree (r := (1 : R)) (f := p)

lemma sco (p : R[X]) {d : ℕ} (hd : p.natDegree ≤ d) (j : ℕ) :
    (zs p).coeff j = ∑ i ∈ range (d+1), p.coeff i * (i.choose j : R) := by
  nth_rw 1 [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)]
  simp only [map_sum, map_mul, sC, map_pow, sX, finsetSum_coeff, coeff_C_mul, coeff_X_add_one_pow]

lemma clm (p : R[X]) (c : R) (j : ℕ) :
    ((X + C c) * p).coeff j = (if j = 0 then 0 else p.coeff (j-1)) + c * p.coeff j := by
  cases j <;> simp [add_mul, coeff_X_mul]

lemma rd [Nontrivial R] (k : ℕ) : (ri R k).natDegree ≤ k := by
  induction k with
  | zero => simp [ri]
  | succ k ih =>
    rw [ris]
    have : (X + (k : R[X]) + 1).natDegree ≤ 1 := by compute_degree
    exact natDegree_mul_le.trans (by omega)

lemma ed [Nontrivial R] (k : ℕ) : (zp R k).natDegree ≤ k := by
  induction k with
  | zero => simp [zp]
  | succ k ih =>
    rw [zp]
    refine natDegree_add_le_of_degree_le ?_ (rd (k+1))
    have : (X + 2 * (k : R[X]) + 3).natDegree ≤ 1 := by compute_degree
    exact natDegree_mul_le.trans (by rw [sdeg]; omega)

lemma od [Nontrivial R] (k : ℕ) : (zo R k).natDegree ≤ k+1 := by
  rw [zo]
  have := ed (R := R) k
  have := rd (R := R) k
  refine natDegree_add_le_of_degree_le ?_ (natDegree_mul_le.trans (by simp; omega))
  have : (2 * (X + 2 * (k : R[X]) + 2)).natDegree ≤ 1 := by compute_degree
  exact natDegree_mul_le.trans (by omega)

lemma rt [Nontrivial R] (k : ℕ) : (ri R k).coeff k = 1 := by
  induction k with
  | zero => simp [ri]
  | succ k ih =>
    rw [ris, show (X + (k : R[X]) + 1) = X+C ((k:R)+1) by simp [add_assoc], clm]
    simp [coeff_eq_zero_of_natDegree_lt ((rd (R := R) k).trans_lt k.lt_succ_self), ih]

lemma et [Nontrivial R] (k : ℕ) : (zp R k).coeff k = (k : R)+1 := by
  induction k with
  | zero => simp [zp]
  | succ k ih =>
    have hd := ed (R := R) k
    rw [zp, coeff_add, rt, show (X + 2*(k : R[X]) + 3) = X+C (2*(k:R)+3) by simp [add_assoc, C_ofNat],
      clm]
    simp [coeff_eq_zero_of_natDegree_lt (show (zs (zp R k)).natDegree < k+1 by rw [sdeg]; omega),
      stp _ hd, ih, Nat.cast_succ]

lemma ot (k : ℕ) : (zo ℚ k).coeff (k+1) = 2*(k:ℚ)+3 := by
  have hd := ed (R := ℚ) k
  rw [zo, mul_assoc, coeff_add,
    show (X + 2*(k : ℚ[X]) + 2) = X+C (2*(k:ℚ)+2) by simp [add_assoc, C_ofNat],
    ← C_ofNat, coeff_C_mul, clm, coeff_X_mul, rt]
  simp [coeff_eq_zero_of_natDegree_lt (show (zp ℚ k).natDegree < k+1 by omega), et]
  ring

lemma nl {p : ℚ[X]} (hp : ∀ j, 0 ≤ p.coeff j) {c : ℚ} (hc : 0 ≤ c) (j : ℕ) :
    0 ≤ ((X+C c)*p).coeff j := by
  rw [clm]
  exact add_nonneg (by split_ifs <;> simp [hp]) (mul_nonneg hc (hp j))

lemma rn (k j : ℕ) : 0 ≤ (ri ℚ k).coeff j := by
  induction k generalizing j with
  | zero => simp only [ri, prod_range_zero, coeff_one]; split_ifs <;> norm_num
  | succ k ih =>
    rw [ris, show (X+(k:ℚ[X])+1) = X+C ((k:ℚ)+1) by simp [add_assoc]]
    exact nl ih (by positivity) j

lemma rp (k j : ℕ) (hj : j ≤ k) : 0 < (ri ℚ k).coeff j := by
  induction k generalizing j with
  | zero => obtain rfl : j = 0 := by omega
            simp [ri]
  | succ k ih =>
    rcases lt_or_eq_of_le hj with h | rfl
    · rw [ris, show (X+(k:ℚ[X])+1) = X+C ((k:ℚ)+1) by simp [add_assoc], clm]
      have hk : 0 < ((k:ℚ)+1) * (ri ℚ k).coeff j := mul_pos (by positivity) (ih j (by omega))
      split_ifs
      · simpa using hk
      · exact add_pos_of_nonneg_of_pos (rn k _) hk
    · simp [rt]

lemma shn {p : ℚ[X]} (hp : ∀ j, 0 ≤ p.coeff j) (j : ℕ) : 0 ≤ (zs p).coeff j := by
  rw [sco p le_rfl]
  exact sum_nonneg fun i _ => mul_nonneg (hp i) (by positivity)

lemma en (k : ℕ) : ∀ j : ℕ, 0 ≤ (zp ℚ k).coeff j := by
  induction k with
  | zero => intro j; simp only [zp, coeff_one]; split_ifs <;> norm_num
  | succ k ih =>
    intro j
    rw [zp, coeff_add, show (X+2*(k:ℚ[X])+3) = X+C (2*(k:ℚ)+3) by simp [add_assoc, C_ofNat]]
    exact add_nonneg (nl (shn ih) (by positivity) j) (rn _ j)

lemma ep (k j : ℕ) (hj : j ≤ k) : 0 < (zp ℚ k).coeff j := by
  cases k with
  | zero => obtain rfl : j = 0 := by omega
            simp [zp]
  | succ k =>
    rw [zp, coeff_add, show (X+2*(k:ℚ[X])+3) = X+C (2*(k:ℚ)+3) by simp [add_assoc, C_ofNat]]
    exact add_pos_of_nonneg_of_pos (nl (shn (en k)) (by positivity) j) (rp _ j hj)

lemma sep (k j : ℕ) (hj : j ≤ k) : 0 < (zs (zp ℚ k)).coeff j := by
  rw [sco _ (ed k)]
  refine lt_of_lt_of_le (b := (zp ℚ k).coeff j) (ep k j hj) ?_
  simpa using
    (single_le_sum (f := fun i => (zp ℚ k).coeff i * (i.choose j : ℚ))
      (fun i _ => mul_nonneg (en k i) (by positivity))
      (show j ∈ range (k+1) from mem_range.mpr (by omega)))

lemma cat (k j : ℕ) (hj : j ≤ k+1) :
    (zp ℚ (k+1)).coeff j ≤ (zo ℚ k).coeff j ∧
      ((zp ℚ (k+1)).coeff j = (zo ℚ k).coeff j ↔ j = 0) := by
  have h := congrArg (coeff · j) (ci (R := ℚ) k)
  simp only [coeff_sub] at h
  cases j with
  | zero =>
    rw [coeff_X_mul_zero] at h
    exact ⟨by linarith, by simp; linarith⟩
  | succ j =>
    rw [coeff_X_mul] at h
    have hp := sep k j (by omega)
    exact ⟨by linarith, by simp; linarith⟩

lemma oc (k : ℕ) : (zo ℚ k).coeff 0 = 4^(k+1)*(k+1).factorial := by
  have he0 (i : ℕ) : (zo ℚ i).coeff 0 = 4*((i:ℚ)+1)*(zp ℚ i).coeff 0 := by
    rw [zo, mul_assoc, coeff_add, coeff_X_mul_zero,
      show (X+2*(i:ℚ[X])+2) = X+C (2*(i:ℚ)+2) by simp [add_assoc, C_ofNat],
      ← C_ofNat, coeff_C_mul, clm]
    simp; ring
  induction k with
  | zero => norm_num [he0, zp]
  | succ k ih =>
    have h := congrArg (coeff · 0) (ci (R := ℚ) k)
    simp only [coeff_sub, coeff_X_mul_zero, sub_eq_zero] at h
    rw [he0, ← h, ih]
    simp only [Nat.cast_succ]
    rw [show k.succ+1 = k+2 by omega, Nat.factorial_succ (k+1), Nat.cast_mul, pow_succ (4:ℚ) (k+1)]
    push_cast
    ring

lemma msh {S : Type*} [CommRing S] (f : R →+* S) (q : R[X]) :
    (zs q).map f = zs (q.map f) := by simp [zs, Polynomial.map_comp]

lemma mri {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) : (ri R k).map f = ri S k := by
  simp [ri, Polynomial.map_prod]

lemma mev {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) : (zp R k).map f = zp S k := by
  induction k with
  | zero => simp [zp]
  | succ k ih => simp [zp, msh, mri, ih]

lemma mdd {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) : (zo R k).map f = zo S k := by
  simp [zo, mev, mri]

lemma opc (k : ℕ) (hp : Nat.Prime (2*k+3)) (j : ℕ) (hj : 1 ≤ j) :
    ∃ z : ℤ, (zo ℚ k).coeff j = (2*(k:ℚ)+3) * (z : ℚ) := by
  generalize hpk : 2*k+3 = p at hp
  have : Fact p.Prime := ⟨hp⟩
  let w := zo (ZMod p) k
  have yj : (2 * (k : (ZMod p)[X]) + 3) = 0 := by
    have : ((2*k+3 : ℕ) : (ZMod p)[X]) = 0 := by rw [hpk]; exact CharP.cast_eq_zero _ p
    simpa using this
  have ye : zs w = w := sub_eq_zero.mp (by dsimp [w]; rw [di, yj, zero_mul])
  have yw (m : ℕ) : w.eval (m : ZMod p) = w.eval 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, ← es, ye, ih]
  have yf : w = C (w.eval 0) := by
    refine eq_of_natDegree_lt_card_of_eval_eq w (C (w.eval 0)) (ι := ZMod p) (f := id)
      Function.injective_id (fun x => ?_) ?_
    · simp only [id_eq, eval_C]
      rw [← yw x.val, ZMod.natCast_zmod_val]
    · rw [natDegree_C, max_eq_left (Nat.zero_le _), ZMod.card]
      exact (od (R := ZMod p) k).trans_lt (by omega)
  have hc : ((zo ℤ k).coeff j : ZMod p) = 0 := by
    have hw := congrArg (coeff · j) yf
    change (Int.castRingHom (ZMod p)) ((zo ℤ k).coeff j) = 0
    rw [← coeff_map, mdd]
    simpa [w, coeff_C, show j ≠ 0 by omega] using hw
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
  refine ⟨z, ?_⟩
  rw [← mdd (Int.castRingHom ℚ), coeff_map, hz]
  subst hpk
  simp

lemma enm (k : ℕ) (hk : 1 ≤ k) :
    ¬ ∀ j : ℕ, 1 ≤ j → ∃ z : ℤ, (zp ℚ k).coeff j = (2*(k:ℚ)+2)*(z : ℚ) := by
  intro h
  obtain ⟨z, hz⟩ := h k hk
  rw [et] at hz
  have yx : ((2*k+2 : ℕ) : ℤ) ∣ ((k+1 : ℕ) : ℤ) := ⟨z, by exact_mod_cast hz⟩
  have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp yx)
  omega

def zt (p : R[X]) (d j : ℕ) : R := if j ≤ d then p.coeff (d-j) else 0

lemma ta (p q : R[X]) (d j : ℕ) : zt (p+q) d j = zt p d j + zt q d j := by
  by_cases h : j ≤ d <;> simp [zt, h, coeff_add]

lemma tsb (p q : R[X]) (d j : ℕ) : zt (p-q) d j = zt p d j - zt q d j := by
  by_cases h : j ≤ d <;> simp [zt, h, coeff_sub]

lemma tsc (p : R[X]) (a : R) (d j : ℕ) : zt (C a*p) d j = a*zt p d j := by
  by_cases h : j ≤ d <;> simp [zt, h, coeff_C_mul]

lemma tXm (p : R[X]) (d j : ℕ) : zt (X*p) (d+1) j = zt p d j := by
  by_cases hj : j ≤ d
  · simp [zt, hj, show j ≤ d+1 by omega, show d+1-j = d-j+1 by omega, coeff_X_mul]
  · by_cases he : j = d+1
    · simp [zt, he]
    · simp [zt, hj, show ¬ j ≤ d+1 by omega]

lemma tCn (p : R[X]) (a : R) (d j : ℕ) : zt (C a*p) (d+1) (j+1) = a*zt p d j := by
  by_cases hj : j ≤ d
  · simp [zt, hj, show j+1 ≤ d+1 by omega, show d+1-(j+1)=d-j by omega, coeff_C_mul]
  · simp [zt, hj, show ¬ j+1 ≤ d+1 by omega]

lemma tln (p : R[X]) (a : R) (d j : ℕ) :
    zt ((X+C a)*p) (d+1) (j+1) = zt p d (j+1) + a*zt p d j := by
  rw [add_mul, ta, tXm, tCn]

lemma ts (p : R[X]) {d : ℕ} (hd : p.natDegree ≤ d) (j : ℕ) :
    zt (zs p) d j = ∑ i ∈ range (j+1), zt p d i * ((d-i).choose (j-i) : R) := by
  by_cases hj : j ≤ d
  · rw [zt, if_pos hj, sco p hd]
    calc
      _ = ∑ i ∈ range (d+1), p.coeff (d-i) * ((d-i).choose (d-j) : R) := by
        simpa using (sum_range_reflect (fun i => p.coeff i * (i.choose (d-j) : R)) (d+1)).symm
      _ = ∑ i ∈ range (j+1), p.coeff (d-i) * ((d-i).choose (d-j) : R) :=
        (sum_subset (range_subset_range.2 (by omega)) fun i hi hn => by
          simp at hi hn
          simp [Nat.choose_eq_zero_of_lt (show d-i < d-j by omega)]).symm
      _ = _ := sum_congr rfl fun i hi => by
        simp at hi
        simp [zt, show i ≤ d by omega,
          Nat.choose_symm_of_eq_add (show d-i = (j-i)+(d-j) by omega)]
  · rw [zt, if_neg hj]
    refine (sum_eq_zero fun i _ => ?_).symm
    by_cases hdi : i ≤ d
    · simp [zt, hdi, Nat.choose_eq_zero_of_lt (show d-i < j-i by omega)]
    · simp [zt, hdi]

noncomputable def sc (d i : ℕ) : ℚ[X] := (cP d).comp (X - C (i : ℚ))

lemma sce (d i k : ℕ) (h : i ≤ k) : (sc d i).eval (k:ℚ) = ((k-i).choose d : ℚ) := by
  rw [sc, eval_comp]
  simp only [eval_sub, eval_X, eval_C, ← Nat.cast_sub h, ce]

lemma scd (d i : ℕ) : (sc d i).natDegree ≤ d :=
  natDegree_comp_le.trans (by rw [natDegree_X_sub_C, mul_one]; exact cnd d)

lemma lnd (a b : ℚ) : (C a * X + C b).natDegree ≤ 1 := by compute_degree

lemma dsp (F : ℕ → ℚ[X]) (d l : ℕ)
    (hld : l ≤ d+1) (hF : ∀ i < l, (F i).natDegree ≤ 2*i+1) :
    (∑ i ∈ range l, F i * sc (d-i) i).natDegree ≤ d+l :=
  natDegree_sum_le_of_forall_le _ _ fun i hi => natDegree_mul_le.trans
    ((Nat.add_le_add (hF i (mem_range.mp hi)) (scd _ _)).trans (by simp at hi; omega))

lemma esp (F : ℕ → ℚ[X]) (p : ℚ[X]) (d l k : ℕ)
    (hF : ∀ i < l, (F i).eval (k:ℚ) = zt p k i) :
    (∑ i ∈ range l, F i * sc (d-i) i).eval (k:ℚ) =
      ∑ i ∈ range l, zt p k i * ((k-i).choose (d-i) : ℚ) := by
  rw [eval_finsetSum]
  refine sum_congr rfl fun i hi => ?_
  rw [eval_mul, hF i (mem_range.mp hi)]
  by_cases hk : i ≤ k
  · rw [sce _ _ _ hk]
  · simp [zt, hk]

lemma rix (j : ℕ) :
    ∃ f : ℚ[X], f.natDegree ≤ 2*j ∧ ∀ k : ℕ, f.eval (k:ℚ) = zt (ri ℚ k) k j := by
  induction j with
  | zero => exact ⟨1, by simp, fun k => by simp [zt, rt]⟩
  | succ j ih =>
    obtain ⟨f, hf, yy⟩ := ih
    have hg : ((X+1)*f).natDegree ≤ 2*j+1 :=
      natDegree_mul_le.trans (by have : (X + 1 : ℚ[X]).natDegree ≤ 1 := by compute_degree
                                 omega)
    obtain ⟨a, ha, hav⟩ := ia (fun k => zt (ri ℚ k) k (j+1)) _ hg fun k => by
      rw [ris, show (X+(k:ℚ[X])+1) = X+C ((k:ℚ)+1) by simp [add_assoc], tln]
      simp [yy]
    exact ⟨a, by omega, hav⟩

lemma eix (j : ℕ) :
    ∃ f : ℚ[X], f.natDegree ≤ 2*j+1 ∧ ∀ k : ℕ, f.eval (k:ℚ) = zt (zp ℚ k) k j := by
  refine Nat.strong_induction_on j fun j ih => ?_
  cases j with
  | zero => exact ⟨X+1, by compute_degree, fun k => by simp [zt, et]⟩
  | succ j =>
    choose! F hFd hFv using ih
    obtain ⟨q, yc, yb⟩ := rix (j+1)
    let g : ℚ[X] := (∑ i ∈ range (j+1), F i * sc (j+1-i) i) +
      (C 2*X+C 3) * (∑ i ∈ range (j+1), F i * sc (j-i) i) + zs q
    have hg : g.natDegree ≤ 2*j+2 := by
      have ha := dsp F (j+1) (j+1) (by omega) hFd
      have hb := dsp F j (j+1) (by omega) hFd
      exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le (by omega)
        (natDegree_mul_le.trans ((Nat.add_le_add (lnd 2 3) hb).trans (by omega))))
        (by rw [sdeg]; omega)
    have yz (k : ℕ) :
        zt (zp ℚ (k+1)) (k+1) (j+1) - zt (zp ℚ k) k (j+1) = g.eval (k:ℚ) := by
      have ya :
          zt (zp ℚ (k+1)) (k+1) (j+1) =
          zt (zs (zp ℚ k)) k (j+1) +
          (2*(k:ℚ)+3)*zt (zs (zp ℚ k)) k j +
          zt (ri ℚ (k+1)) (k+1) (j+1) := by
        rw [zp, show (X+2*(k:ℚ[X])+3) = X+C (2*(k:ℚ)+3) by simp [add_assoc, C_ofNat],
          ta, tln]
      rw [ts _ (ed k) (j+1), sum_range_succ, ts _ (ed k) j] at ya
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at ya
      have ha := esp F (zp ℚ k) (j+1) (j+1) k fun i hi => hFv i hi k
      have hb := esp F (zp ℚ k) j (j+1) k fun i hi => hFv i hi k
      simp only [g, eval_add, eval_mul, eval_C, eval_X, es, ← Nat.cast_succ]
      rw [ha, hb, yb]
      linarith [ya]
    obtain ⟨f, hf, hv⟩ := ia (fun k => zt (zp ℚ k) k (j+1)) g hg yz
    exact ⟨f, by omega, hv⟩

lemma oix (j : ℕ) :
    ∃ f : ℚ[X], f.natDegree ≤ 2*j+1 ∧ ∀ k : ℕ, f.eval (k:ℚ) = zt (zo ℚ k) (k+1) j := by
  cases j with
  | zero => exact ⟨C 2*X+C 3, lnd 2 3, fun k => by simp [zt, ot]⟩
  | succ j =>
    obtain ⟨e, yk, yl⟩ := eix (j+1)
    obtain ⟨b, ym, yn⟩ := eix j
    obtain ⟨q, yc, yb⟩ := rix (j+1)
    refine ⟨C 2 * (e+(C 2*X+C 2)*b)+q, ?_, ?_⟩
    · refine natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans
        (natDegree_add_le_of_degree_le yk (natDegree_mul_le.trans
          ((Nat.add_le_add (lnd 2 2) ym).trans (by omega))))) (yc.trans (by omega))
    · intro k
      simp only [eval_add, eval_mul, eval_C, eval_X, yl, yn, yb]
      rw [zo, mul_assoc, ta, tXm,
        show (X+2*(k:ℚ[X])+2) = X+C (2*(k:ℚ)+2) by simp [add_assoc, C_ofNat],
        ← C_ofNat, tsc, tln]

noncomputable def eiP (i : ℕ) : ℚ[X] := Classical.choose (eix i)
noncomputable def oiP (i : ℕ) : ℚ[X] := Classical.choose (oix i)

lemma eie (i k : ℕ) : (eiP i).eval (k:ℚ) = zt (zp ℚ k) k i :=
  (Classical.choose_spec (eix i)).2 k

lemma oid (i : ℕ) : (oiP i).natDegree ≤ 2*i+1 := (Classical.choose_spec (oix i)).1

lemma oie (i k : ℕ) : (oiP i).eval (k:ℚ) = zt (zo ℚ k) (k+1) i :=
  (Classical.choose_spec (oix i)).2 k

lemma ii (j : ℕ) :
    (∑ i ∈ range (j+1), oiP i * zs (sc (j+1-i) i)) =
      (C 2*X+C 3) * ∑ i ∈ range (j+1), eiP i * sc (j-i) i := by
  apply rpe0
  intro k
  have yo :
    (∑ i ∈ range (j+1), oiP i * zs (sc (j+1-i) i)).eval (k:ℚ) =
      ∑ i ∈ range (j+1), zt (zo ℚ k) (k+1) i * ((k+1-i).choose (j+1-i) : ℚ) := by
    rw [eval_finsetSum]
    refine sum_congr rfl fun i hi => ?_
    simp only [eval_mul, es, ← Nat.cast_succ, oie]
    by_cases h : i ≤ k+1
    · rw [sce _ _ _ h]
    · simp [zt, h]
  have yg := esp eiP (zp ℚ k) j (j+1) k fun i _ => eie i k
  have h := congrArg (zt · (k+1) (j+1)) (di (R := ℚ) k)
  rw [tsb, show (2*(k:ℚ[X])+3) = C (2*(k:ℚ)+3) by simp [C_ofNat],
    tCn, ts _ (od k) (j+1), sum_range_succ, ts _ (ed k) j] at h
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  rw [yo, eval_mul, yg]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  linarith [h]

lemma rti (j : ℕ) : (oiP j).eval (-3/2 : ℚ) = 0 := by
  refine Nat.strong_induction_on j fun j ih => ?_
  have h := congrArg (eval (-3/2 : ℚ)) (ii j)
  simp only [eval_finsetSum, eval_mul, eval_add, eval_C, eval_X, es] at h
  have hs : (∑ i ∈ range j, (oiP i).eval (-3/2 : ℚ) *
        (sc (j+1-i) i).eval ((-3/2 : ℚ)+1)) = 0 :=
    sum_eq_zero fun i hi => by rw [ih i (mem_range.mp hi), zero_mul]
  rw [show (2:ℚ)*(-3/2)+3 = 0 by norm_num, zero_mul, sum_range_succ, hs, zero_add,
    show j+1-j = 1 by omega] at h
  have y0 : (sc 1 j).eval ((-3/2 : ℚ)+1) = -1/2 - (j:ℚ) := by
    simp [sc, cP, descPochhammer_one]
    ring
  rw [y0] at h
  exact (mul_eq_zero.mp h).resolve_right (by linarith [Nat.cast_nonneg (α := ℚ) j])

lemma cip (f : ℚ[X]) (d : ℕ) (hd : f.natDegree ≤ d)
    (hf : ∀ k : ℕ, ∃ z : ℤ, f.eval (k : ℚ) = (z : ℚ)) :
    ∃ r : ℤ[X], ∀ n : ℤ, ((r.eval n : ℤ) : ℚ) =
      2^d * (d.factorial : ℚ) * f.eval (((n : ℚ)-3)/2) := by
  choose z hz using inw f hf
  let r : ℤ[X] := ∑ i ∈ range (d+1), C (z i * 2^(d-i) * (d.factorial / i.factorial : ℕ)) *
    ∏ j ∈ range i, (X - C (3+2*(j:ℤ)))
  refine ⟨r, fun n => ?_⟩
  have ya := congrArg (eval (((n:ℚ)-3)/2)) (nd f hd)
  simp only [eval_finsetSum, eval_mul, eval_C] at ya
  rw [ya, mul_sum]
  simp only [r, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X,
    Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_sub, Int.cast_add, Int.cast_ofNat,
    Int.cast_natCast]
  refine sum_congr rfl fun i hi => ?_
  have hid : i ≤ d := by have := mem_range.mp hi; omega
  have yp : (∏ j ∈ range i, ((n:ℚ)-(3+2*(j:ℚ)))) =
      2^i * (descPochhammer ℚ i).eval (((n:ℚ)-3)/2) := by
    rw [descPochhammer_eval_eq_prod_range,
      show (∏ j ∈ range i, ((n:ℚ)-(3+2*(j:ℚ)))) =
        ∏ j ∈ range i, ((2:ℚ) * ((((n:ℚ)-3)/2)-(j:ℚ))) from prod_congr rfl fun j _ => by ring,
      prod_mul_distrib]
    simp
  rw [yp, hz]
  simp only [Int.cast_pow, Int.cast_ofNat, cP, eval_mul, eval_C]
  have yq : ((d.factorial / i.factorial : ℕ) : ℚ) * (i.factorial : ℚ) =
      (d.factorial : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hid)
  have yh : (2:ℚ)^(d-i) * 2^i = 2^d := by rw [← pow_add, Nat.sub_add_cancel hid]
  have yr : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  field_simp [yr]
  linear_combination
    (z i : ℚ) * (2:ℚ)^(d-i) * 2^i * (descPochhammer ℚ i).eval (((n:ℚ)-3)/2) * yq +
    (z i : ℚ) * (d.factorial : ℚ) * (descPochhammer ℚ i).eval (((n:ℚ)-3)/2) * yh

lemma oii (i k : ℕ) : ∃ z : ℤ, (oiP i).eval (k:ℚ) = (z:ℚ) := by
  rw [oie]
  by_cases h : i ≤ k+1
  · refine ⟨(zo ℤ k).coeff (k+1-i), ?_⟩
    rw [zt, if_pos h, ← mdd (Int.castRingHom ℚ), coeff_map]
    rfl
  · exact ⟨0, by simp [zt, h]⟩

lemma occ (k : ℕ) (hn : ¬ Nat.Prime (2*k+3)) :
    ∃ j : ℕ, 1 ≤ j ∧ ¬ ∃ z : ℤ, (zo ℚ k).coeff j = ((2*k+3 : ℕ):ℚ)*z := by
  generalize hN : 2*k+3 = n at hn ⊢
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hlt : p < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpn) fun he => hn (he ▸ hp)
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨h, hh⟩ := hp.eq_two_or_odd'.resolve_left hp2
  have h2 := hp.two_le
  obtain ⟨r, hr⟩ := cip (oiP h) p (by rw [hh]; exact oid h) (oii h)
  obtain ⟨s, hs⟩ : (X : ℤ[X]) ∣ r := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    have hv := hr 0
    rw [show (((0:ℤ):ℚ)-3)/2 = -3/2 by norm_num, rti h, mul_zero] at hv
    exact_mod_cast hv
  have hsv (m : ℤ) : (m:ℚ) * ((s.eval m : ℤ) : ℚ) =
      2^p * (p.factorial:ℚ) * (oiP h).eval (((m:ℚ)-3)/2) := by
    simpa [hs] using hr m
  let u : ℕ := 2^p * (p-1).factorial * 4^h * h.factorial
  have hsp : s.eval (p:ℤ) = (u:ℤ) := by
    have hv := hsv (p:ℤ)
    have yd : h-1+1 = h := by omega
    have y1 : ((p:ℚ)-3)/2 = ((h-1:ℕ):ℚ) := by
      rw [Nat.cast_sub (by omega), hh]; push_cast; ring
    have yi : (oiP h).eval ((h-1:ℕ):ℚ) = 4^h * (h.factorial:ℚ) := by
      rw [oie, yd, zt, if_pos le_rfl, Nat.sub_self, oc, yd]
    rw [Int.cast_natCast, y1, yi] at hv
    have y2 : (p.factorial:ℚ) = (p:ℚ) * ((p-1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred hp.ne_zero).symm
    rw [y2] at hv
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_natCast]
    apply mul_left_cancel₀ (show (p:ℚ) ≠ 0 by exact_mod_cast hp.ne_zero)
    convert hv using 1 <;> simp [u, Nat.cast_mul, Nat.cast_pow] <;> ring
  have ys : ¬ p ∣ u := by
    have h2 : ¬ p ∣ 2 := fun hd => hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) h2)
    simp only [u, hp.dvd_mul, hp.dvd_factorial]
    rintro (((ha | ha) | ha) | ha)
    · exact h2 (hp.dvd_of_dvd_pow ha)
    · omega
    · exact h2 (hp.dvd_of_dvd_pow (show p ∣ 2^2 from hp.dvd_of_dvd_pow ha))
    · omega
  refine ⟨k+1-h, by omega, ?_⟩
  rintro ⟨z, hz⟩
  have hv := hsv (n:ℤ)
  rw [Int.cast_natCast, show ((n:ℚ)-3)/2 = k by rw [← hN]; push_cast; ring,
    oie, zt, if_pos (by omega : h ≤ k+1), hz] at hv
  have hsn : s.eval (n:ℤ) = ((2^p * p.factorial : ℕ):ℤ) * z := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    apply mul_left_cancel₀ (Nat.cast_ne_zero.2 (by omega : n ≠ 0))
    convert hv using 1 <;> ring
  have hsd : (p:ℤ) ∣ s.eval (n:ℤ) := by
    rw [hsn]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr
      (dvd_mul_of_dvd_right (hp.dvd_factorial.mpr le_rfl) _)) _
  have he := ((Int.natCast_dvd_natCast.mpr hpn).sub dvd_rfl : (p:ℤ) ∣ (n:ℤ) - (p:ℤ)).trans
    (sub_dvd_eval_sub (n:ℤ) (p:ℤ) s)
  have yt := (dvd_iff_dvd_of_dvd_sub he).mp hsd
  rw [hsp] at yt
  exact ys (Int.natCast_dvd_natCast.mp yt)

lemma rc (n : ℕ) (he : Even n) (hn : 2 ≤ n) (j : ℕ)
    (hj : j ≤ (n-2)/2) :
    (P n).coeff j ≤ (P (n-1)).coeff j ∧
      ((P n).coeff j = (P (n-1)).coeff j ↔ j=0) := by
  obtain ⟨m, hm⟩ := he
  by_cases h2 : n=2
  · obtain rfl : j = 0 := by omega
    subst h2
    norm_num [P]
  · rw [show n-1 = 2*(m-2)+3 by omega, show n = 2*(m-2+1)+2 by omega, (emt (m-2+1)).1,
      (emt (m-2)).2]
    exact cat _ j (by omega)

lemma rpr (n : ℕ) (hn : 2 ≤ n) :
    (∀ j : ℕ, 1 ≤ j → ∃ z : ℤ, (P n).coeff j = (n : ℚ)*z) ↔ n.Prime := by
  obtain ⟨k, hk, rfl | rfl⟩ : ∃ k, k = n/2-1 ∧ (n=2*k+2 ∨ n=2*k+3) := ⟨_, rfl, by omega⟩
  · rw [(emt k).1]
    by_cases hk : k=0
    · subst hk
      norm_num [zp]
      intro j hj
      exact ⟨0, by simp [coeff_one, show j ≠ 0 by omega]⟩
    · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      exact iff_of_false (enm k (by omega)) fun h => by
        rcases h.eq_two_or_odd with hh | hh <;> omega
  · rw [(emt k).2]
    refine ⟨fun h => by_contra fun hp => ?_, fun hp j hj => ?_⟩
    · obtain ⟨j, hj, y3⟩ := occ k hp
      exact y3 (h j hj)
    · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using opc k hp j hj

end SC

theorem OMA.solution : type_of% @OMA.S_oeis_a174531.main := ⟨SC.rc, SC.rpr⟩
