import OMAStatements.S_oeis_a360753

/-!
# The inverse of the A360657 triangle

For the inverse triangle and its exponential Riordan description, see §2.4 of Sela Fried’s
[Proofs of conjectures concerning a triangle associated with 2-Stirling numbers](https://oeis.org/A360657/a360657.pdf).
We use polynomial changes of basis over the integers. The forward and reverse Newton
bases identify each row of the given triangle with the coefficients of a translated
power. A translated-coefficient functional extracts the inverse Abel basis and satisfies
the signed recurrence for A354795.

Credit: @drobison00
-/

open Finset Polynomial
open OMA.S_oeis_a360753
namespace MatrixInverse
noncomputable section

private def weight : ℕ → ℤ
  | 0 => 0
  | k+1 => (k:ℤ)+2

/-- Newton polynomials for the forward connection matrix, whose knots are 0, 2, 3, … . -/
private def basisP : ℕ → ℤ[X]
  | 0 => 1
  | r+1 => (X - C (weight r)) * basisP r

private theorem A_gt (n k : ℕ) (h : n < k) : A n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [A]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [A, ih k (by omega), ih (k+1) (by omega)]

private theorem A_diag (n : ℕ) : A n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [A,ih,A_gt n (n+1) (by omega)]

private theorem mul_basis (j : ℕ) : X * basisP j = basisP (j+1) + C (weight j) * basisP j := by
  rw [basisP]; ring

private theorem pow_expansion (n : ℕ) :
    X^n = ∑ j ∈ range (n+1), C (A n j) * basisP j := by
  induction n with
  | zero => simp [A,basisP]
  | succ n ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    simp_rw [show ∀ j, X * (C (A n j) * basisP j) =
        C (A n j) * basisP (j+1) + C (A n j * weight j) * basisP j by
      intro j; rw [map_mul, basisP]; ring]
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (f := fun j => C (A (n+1) j) * basisP j)]
    simp only [A, map_zero, zero_mul, add_zero]
    simp_rw [map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_range_succ' (f := fun j => C (A n j * weight j) * basisP j)]
    simp only [weight, mul_zero, map_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ]
    simp only [A_gt n (n+1) (by omega), mul_zero, map_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_comm (A n (j+1)), add_mul]

private theorem coeff_gt (r i : ℕ) (hi : r < i) : (basisP r).coeff i = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  suffices (basisP r).natDegree ≤ r by omega
  induction r with
  | zero => simp [basisP]
  | succ r ih =>
    exact (Polynomial.natDegree_mul_le ..).trans (by
      have := Polynomial.natDegree_sub_le (X : ℤ[X]) (C (weight r))
      simp only [natDegree_X, natDegree_C, sup_of_le_left (Nat.zero_le 1)] at this
      omega)

private theorem monic_basis (r : ℕ) : (basisP r).Monic := by
  induction r with
  | zero => simp [basisP]
  | succ r ih => exact (Polynomial.monic_X_sub_C _).mul ih

private theorem degree_basis (r : ℕ) : (basisP r).natDegree = r := by
  induction r with
  | zero => simp [basisP]
  | succ r ih =>
    rw [basisP, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (monic_basis r).ne_zero,
      Polynomial.natDegree_X_sub_C, ih, Nat.add_comm]

private theorem B_coeff (r i : ℕ) : B r i = (basisP r).coeff i := by
  induction r using Nat.strong_induction_on generalizing i with
  | h r ih =>
    rw [B]
    split_ifs with hlt heq
    · exact (coeff_gt r i hlt).symm
    · subst i
      simpa only [degree_basis] using (monic_basis r).coeff_natDegree.symm
    · have hri : i < r := by omega
      have he := congrArg (fun p : ℤ[X] => p.coeff i) (pow_expansion r)
      rw [Finset.sum_range_succ, A_diag, map_one, one_mul,
        Polynomial.coeff_add, Polynomial.finsetSum_coeff] at he
      simp only [Polynomial.coeff_X_pow, if_neg (Ne.symm heq),
        Polynomial.coeff_C_mul] at he
      rw [Fin.sum_univ_eq_sum_range (fun j => if i ≤ j then A r j * B j i else 0)]
      have hs : (∑ j ∈ range r, if i ≤ j then A r j * B j i else 0) =
          ∑ j ∈ range r, A r j * (basisP j).coeff i := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h : i ≤ j
        · simp [h, ih j (mem_range.mp hj)]
        · simp [h, coeff_gt j i (by omega)]
      rw [hs]
      linear_combination he

private theorem basis_dvd {r s : ℕ} (h : r ≤ s) : basisP r ∣ basisP s := by
  induction h with
  | refl => exact dvd_refl _
  | step _ ih => exact ih.trans (by rw [basisP]; exact dvd_mul_left _ _)

/-- Highest possible remainder coefficient modulo the next Newton polynomial. -/
private def topCoeff (m : ℕ) : ℤ[X] →+ ℤ where
  toFun f := (f %ₘ basisP (m+1)).coeff m
  map_zero' := by simp
  map_add' := by simp [Polynomial.add_modByMonic]

private theorem top_scalar (m : ℕ) (a : ℤ) (f : ℤ[X]) :
    topCoeff m (C a * f) = a * topCoeff m f := by
  rw [← Polynomial.smul_eq_C_mul, map_zsmul, zsmul_eq_mul, Int.cast_id]

private theorem top_small {m : ℕ} {f : ℤ[X]} (h : f.natDegree ≤ m) :
    topCoeff m f = f.coeff m := by
  change (f %ₘ basisP (m+1)).coeff m = _
  rw [(Polynomial.modByMonic_eq_self_iff (monic_basis _)).mpr]
  by_cases hf : f = 0
  · rw [hf, Polynomial.degree_zero, Polynomial.degree_eq_natDegree (monic_basis _).ne_zero]; exact WithBot.bot_lt_coe _
  rw [Polynomial.degree_eq_natDegree hf, Polynomial.degree_eq_natDegree (monic_basis _).ne_zero,
    degree_basis, Nat.cast_lt]
  omega

private theorem top_dvd {m : ℕ} {f : ℤ[X]} (h : basisP (m+1) ∣ f) :
    topCoeff m f = 0 := by
  change (f %ₘ basisP (m+1)).coeff m = _
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_basis _)).mpr h, Polynomial.coeff_zero]

private theorem top_basis (m r : ℕ) : topCoeff m (basisP r) = if r = m then 1 else 0 := by
  by_cases hr : r ≤ m
  · rw [top_small (by simpa [degree_basis] using hr)]
    split_ifs with he
    · subst r
      simpa only [degree_basis] using
        (Polynomial.coeff_natDegree (p := basisP m)).trans (monic_basis m).leadingCoeff
    · exact coeff_gt r m (by omega)
  · rw [top_dvd (basis_dvd (by omega)), if_neg (by omega)]

private theorem top_pow (m r : ℕ) : topCoeff m (X^r) = A r m := by
  rw [pow_expansion, map_sum]
  simp_rw [top_scalar, top_basis]
  by_cases h : m ≤ r
  · simp [mul_ite, show m < r+1 by omega]
  · simp [mul_ite, show ¬m<r+1 by omega, A_gt r m (by omega)]

private theorem top_shifted (m r : ℕ) :
    topCoeff m (X^m * basisP r) = ∑ i ∈ range (r+1), B r i * A (m+i) m := by
  have h := (basisP r).as_sum_range_C_mul_X_pow
  rw [degree_basis] at h
  conv_lhs => rw [h, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show X^m * (C ((basisP r).coeff i) * X^i) =
      C ((basisP r).coeff i) * X^(m+i) by rw [pow_add]; ring,
    top_scalar, top_pow, B_coeff]

/-- Newton polynomials built from the same knots in reverse order. -/
private def revP (m : ℕ) : ℕ → ℤ[X]
  | 0 => 1
  | j+1 => (X - C (weight (m-j))) * revP m j

private theorem rev_monic (m j : ℕ) : (revP m j).Monic := by
  induction j with
  | zero => simp [revP]
  | succ j ih => exact (Polynomial.monic_X_sub_C _).mul ih

private theorem rev_degree (m j : ℕ) : (revP m j).natDegree = j := by
  induction j with
  | zero => simp [revP]
  | succ j ih =>
    rw [revP, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (rev_monic m j).ne_zero,
      Polynomial.natDegree_X_sub_C, ih, Nat.add_comm]

private theorem rev_expand (m s : ℕ) (f : ℤ[X]) (hf : f.natDegree ≤ s) :
    ∃ a : ℕ → ℤ, f = ∑ i ∈ range (s+1), C (a i) * revP m i := by
  induction s generalizing f with
  | zero =>
    exact ⟨fun _ => f.coeff 0, by simpa [revP] using Polynomial.eq_C_of_natDegree_le_zero hf⟩
  | succ s ih =>
    let q := f - C (f.coeff (s+1)) * revP m (s+1)
    have hs : q.natDegree ≤ s := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      change (f - _ * _).coeff j = 0
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases he : j = s+1
      · subst j
        have hc := (rev_monic m (s+1)).coeff_natDegree
        rw [rev_degree] at hc
        simp [hc]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (p := revP m (s+1)) (by rw [rev_degree]; omega)]
        ring
    obtain ⟨a,ha⟩ := ih q hs
    refine ⟨fun i => if i = s+1 then f.coeff i else a i, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    have he : (∑ i ∈ range (s+1), C (if i = s+1 then f.coeff i else a i) * revP m i)
        = ∑ i ∈ range (s+1), C (a i) * revP m i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_neg (Nat.ne_of_lt (mem_range.mp hi))]
    rw [he, ← ha]
    simp [q]

private theorem glued (m j : ℕ) (hj : j ≤ m+1) :
    basisP (m+1-j) * revP m j = basisP (m+1) := by
  induction j with
  | zero => simp [revP]
  | succ j ih =>
    have hi := ih (by omega)
    rw [show m+1-j = (m-j)+1 by omega, basisP] at hi
    rw [show m+1-(j+1) = m-j by omega, revP]
    rw [← hi]
    ring

private theorem rev_dvd (m : ℕ) {r s : ℕ} (h : r ≤ s) : revP m r ∣ revP m s := by
  induction h with
  | refl => exact dvd_refl _
  | step _ ih => exact ih.trans (by rw [revP]; exact dvd_mul_left _ _)

/-- The two Newton products have top remainder coefficient one on the diagonal.
Below it their degree is too small, and above it the full knot product divides them. -/
private theorem duality (m j i : ℕ) (hj : j ≤ m) :
    topCoeff m (basisP (m-j) * revP m i) = if j=i then 1 else 0 := by
  let p := basisP (m-j) * revP m i
  have hm : p.Monic := (monic_basis _).mul (rev_monic _ _)
  have hd : p.natDegree = m-j+i := by
    rw [show p = _ by rfl, Polynomial.natDegree_mul (monic_basis _).ne_zero (rev_monic _ _).ne_zero,
      degree_basis, rev_degree]
  change topCoeff m p = _
  obtain hi | rfl | hi := lt_trichotomy i j
  · rw [if_neg (by omega), top_small (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [if_pos rfl, top_small (by omega)]
    have hh : p.natDegree = m := by omega
    simpa only [hh] using hm.coeff_natDegree
  · rw [if_neg (by omega), top_dvd]
    have eq := glued m (j+1) (by omega)
    rw [show m+1-(j+1) = m-j by omega] at eq
    rw [← eq]
    exact mul_dvd_mul_left _ (rev_dvd _ (by omega))

private theorem rev_T (m : ℕ) :
    X^m = ∑ j ∈ range (m+1), C (T (m+1) (j+1)) * revP m j := by
  obtain ⟨a,ha⟩ := rev_expand m m (X^m) (by simp)
  have hc (j : ℕ) (hj : j ≤ m) : T (m+1) (j+1) = a j := by
    have hs := congrArg (fun f : ℤ[X] => topCoeff m (f * basisP (m-j))) ha
    change topCoeff m (X^m * basisP (m-j)) = _ at hs
    rw [top_shifted] at hs
    simp only [Finset.sum_mul, map_sum] at hs
    simp_rw [show ∀ i, C (a i) * revP m i * basisP (m-j) =
       C (a i) * (basisP (m-j) * revP m i) by intro i; ring, top_scalar, duality m j _ hj] at hs
    have hmj : j < m+1 := by omega
    simpa [T, Nat.not_lt.mpr hj, hmj, mul_ite] using hs
  rw [ha]
  exact Finset.sum_congr rfl fun j hj => by rw [hc j (by simpa using Nat.le_of_lt_succ (mem_range.mp hj))]


private def rise : ℕ → ℤ[X]
  | 0 => 1
  | n+1 => (X+C (n:ℤ)) * rise n

private def abel (n : ℕ) : ℤ[X] := X*(X+C (n:ℤ))^(n-1)

private def L (k : ℕ) : ℤ[X] →ₗ[ℤ] ℤ :=
  (lcoeff ℤ k).comp (taylor (-(k:ℤ)))

private theorem L_apply (k : ℕ) (f : ℤ[X]) :
    L k f = (taylor (-(k:ℤ)) f).coeff k := rfl

private theorem rise_deg (n : ℕ) : (rise n).natDegree = n := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    have hm : rise n ≠ 0 := by
      cases n with
      | zero => simp [rise]
      | succ n => intro h; rw [h] at ih; simp at ih
    rw [rise,natDegree_mul (X_add_C_ne_zero _) hm, natDegree_X_add_C,ih,Nat.add_comm]

private theorem rise_monic (n : ℕ) : (rise n).Monic := by
  induction n with
  | zero => exact monic_one
  | succ n ih => exact (monic_X_add_C _).mul ih

private theorem L_diag (n : ℕ) : L n (rise n) = 1 := by
  rw [L_apply]
  have hh := coeff_taylor_natDegree (-(n:ℤ)) (rise n)
  rw [rise_deg] at hh
  exact hh.trans (rise_monic n)

private theorem L_above (n k : ℕ) (h : n<k) : L k (rise n) = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  simpa [natDegree_taylor,rise_deg] using h

private theorem rise_shift (n : ℕ) : rise (n+1) = X * taylor 1 (rise n) := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    conv_lhs => rw [rise,ih]
    conv_rhs => rw [rise,taylor_mul,map_add,taylor_X,taylor_C]
    push_cast
    simp only [map_add]
    ring

private theorem rise_diff (n : ℕ) :
    rise (n+1) = taylor 1 (rise (n+1)) - C ((n:ℤ)+1)*taylor 1 (rise n) := by
  conv_lhs => rw [rise_shift]
  conv_rhs => rw [rise, taylor_mul,map_add,taylor_X,taylor_C]
  simp only [map_add]
  ring

private theorem L_recur (n k : ℕ) :
    L (k+1) (rise (n+2)) =
      ((n:ℤ)-(k:ℤ))*L (k+1) (rise (n+1)) +
      L k (rise (n+1)) - ((n:ℤ)+1)*L k (rise n) := by
  simp only [L_apply]
  conv_lhs => rw [rise,taylor_mul,map_add,taylor_X,taylor_C]
  simp only [add_mul,coeff_add,coeff_X_mul,coeff_C_mul]
  have he := congrArg (fun p : ℤ[X] => (taylor (-((k+1:ℕ):ℤ)) p).coeff k) (rise_diff n)
  simp only [map_sub,taylor_mul,taylor_C,taylor_taylor,coeff_sub,coeff_C_mul] at he
  push_cast at he ⊢
  rw [show -((k:ℤ)+1)+1 = -(k:ℤ) by ring] at he
  linarith

private theorem L_abel (j k : ℕ) :
    L (k+1) (abel (j+1)) = if j=k then 1 else 0 := by
  rw [L_apply,abel,taylor_mul,taylor_X,taylor_pow,map_add,taylor_X,taylor_C]
  simp only [Nat.add_sub_cancel,add_mul,coeff_add,coeff_X_mul,coeff_C_mul]
  rw [add_assoc,← map_add,coeff_X_add_C_pow,coeff_X_add_C_pow]
  push_cast
  have e : -((k:ℤ)+1)+((j:ℤ)+1) = (j:ℤ)-k := by ring
  rw [e]
  rcases lt_trichotomy j k with hj|rfl|hj
  · simp [Nat.choose_eq_zero_of_lt hj,Nat.choose_eq_zero_of_lt (by omega : j<k+1),hj.ne]
  · simp
  · simp only [if_neg hj.ne']
    have hc := congrArg (fun z : ℕ => (z:ℤ)) (Nat.choose_succ_right_eq j k)
    push_cast [Nat.cast_sub (by omega : k≤j)] at hc
    rw [show j-k = (j-(k+1))+1 by omega,pow_succ]
    linear_combination -((j:ℤ)-k)^(j-(k+1))*hc

private theorem signed_recur (n k : ℕ) (hk : k ≤ n) :
    A354795 (n+2) (k+1) =
      ((n:ℤ)-(k:ℤ))*A354795 (n+1) (k+1) +
      A354795 (n+1) k - ((n:ℤ)+1)*A354795 n k := by
  unfold A354795
  simp only [if_neg (show ¬ n+2<k+1 by omega),if_neg (show ¬ n+1<k+1 by omega),
    if_neg (show ¬ n+1<k by omega),if_neg (by omega : ¬ n<k)]
  rw [t.eq_def (n+2) (k+1)]
  simp only [if_neg (show ¬ n+2=k+1 by omega), if_neg (show ¬ n+2<k+1 by omega),
    if_neg (by omega : k+1 ≠ 0),Nat.add_sub_cancel,
    Nat.add_sub_add_right,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [show n+2-(k+1) = n+1-k by omega,show n+2-1=n+1 by omega,show n+1-k = (n-k)+1 by omega,pow_succ]
  ring

private theorem L_rise_signed (n k : ℕ) : L k (rise n) = A354795 n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rcases lt_trichotomy n k with h|rfl|h
    · simp [L_above n k h,A354795,h]
    · rw [L_diag,A354795, t.eq_def n n]
      simp
    · cases k with
      | zero =>
        cases n with
        | zero => omega
        | succ n =>
          rw [L_apply,rise_shift,Nat.cast_zero,neg_zero,taylor_zero,coeff_X_mul_zero]
          rw [A354795,t.eq_def (n+1) 0]
          simp
      | succ k =>
        obtain ⟨n,rfl⟩ : ∃ a, n=a+2 := ⟨n-2,by omega⟩
        rw [L_recur, signed_recur n k (by omega), ih (n+1) (by omega), ih n (by omega),
          ih (n+1) (by omega)]

private theorem L_rise_row (n k : ℕ) :
    L k (X * rise n) = A354795 (n+1) k - (n:ℤ)*A354795 n k := by
  have h : X*rise n = rise (n+1) - (n:ℤ) • rise n := by
    rw [rise,smul_eq_C_mul]
    ring
  rw [h,map_sub,map_smul,L_rise_signed,L_rise_signed,smul_eq_mul]

private theorem translated_rev (m j : ℕ) (hj : j ≤ m) :
    taylor ((m:ℤ)+1) (revP m j) = rise j := by
  induction j with
  | zero => simp [revP,rise]
  | succ j ih =>
    have h : m-j = (m-j-1)+1 := by omega
    rw [revP, taylor_mul, map_sub, taylor_X, taylor_C, ih (by omega), rise]
    congr 1
    have hw : weight (m-j) = (m:ℤ)+1-j := by
      rw [h,weight]
      omega
    rw [hw]
    simp only [map_add,map_sub]
    ring

private theorem T_row (n : ℕ) : abel (n+1) =
    ∑ j ∈ range (n+1), C (T (n+1) (j+1)) * (X*rise j) := by
  have h := congrArg (taylor ((n:ℤ)+1)) (rev_T n)
  simp only [taylor_X_pow,map_sum,taylor_mul,taylor_C] at h
  unfold abel
  rw [Nat.add_sub_cancel]
  push_cast
  rw [h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [translated_rev _ _ (by simpa using Nat.le_of_lt_succ (mem_range.mp hj))]
  ring


private theorem T_diag (n : ℕ) : T (n+1) (n+1) = 1 := by
  have hb : B 0 0 = 1 := by rw [B]; decide
  simp [T, hb, A_diag]

private theorem row_above (j k : ℕ) (h : j < k) :
    L (k+1) (X*rise j) = 0 := by
  rw [L_rise_row]
  simp [A354795, show j+1 < k+1 by omega, show j < k+1 by omega]

private theorem row_diag (n : ℕ) : L (n+1) (X*rise n) = 1 := by
  rw [L_rise_row]
  simp only [A354795, lt_self_iff_false, if_false, Nat.sub_self, pow_zero,
    one_mul, Nat.lt_succ_self, if_true, mul_zero, sub_zero]
  rw [t]
  simp

/-- Extract the coefficient of each Abel polynomial and use the defining recursion of the inverse. -/
private theorem inverse_row (n k : ℕ) :
    T_inv (n+1) (k+1) = L (k+1) (X*rise n) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rw [T_inv]
    rcases lt_trichotomy n k with h | rfl | h
    · rw [if_pos (by omega), row_above n k h]
    · rw [if_neg (by omega), if_pos rfl, row_diag]
    · rw [if_neg (by omega), if_neg (by omega)]
      have eq := congrArg (L (k+1)) (T_row n)
      rw [L_abel, if_neg (by omega), map_sum] at eq
      simp_rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul] at eq
      rw [Finset.sum_range_succ, T_diag, one_mul] at eq
      rw [Fin.sum_univ_eq_sum_range (fun j => if k+1 ≤ j then T (n+1) j * T_inv j (k+1) else 0),
        Finset.sum_range_succ']
      try rw [if_neg (by omega : ¬ k+1 ≤ 0), add_zero]
      have se : (∑ i ∈ range n, if k+1 ≤ i+1 then T (n+1) (i+1) * T_inv (i+1) (k+1) else 0) =
          ∑ i ∈ range n, T (n+1) (i+1) * L (k+1) (X*rise i) := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hh : k+1 ≤ i+1
        · rw [if_pos hh, ih i (mem_range.mp hi)]
        · rw [if_neg hh, row_above _ _ (by omega), mul_zero]
      rw [se]
      linear_combination eq

private theorem result : ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    T_inv n k = A354795 n k - ((n : ℤ) - 1) * A354795 (n - 1) k := by
  intro n k hk hkn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  simpa using (inverse_row m j).trans (L_rise_row m (j+1))

end
end MatrixInverse

theorem OMA.solution : type_of% @OMA.S_oeis_a360753.main := MatrixInverse.result
