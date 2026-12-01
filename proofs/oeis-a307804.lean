import OMAStatements.S_oeis_a307804

/-!
Proof sketch. With F the exponential generating function of b (b 0 replaced by 0), column k of the
table has EGF F^k/k! (exponential Bell polynomials), shown by induction on k via the derivative.
(a) coefficient n of F^n is b 1 ^ n. (b) the series A with EGF coefficients aux b (j-1) satisfies
A * F' = X * F' - F, which multiplied by F^(k-1)/(k-1)! gives the column recurrence.
(c) substituting F into rate b hb gives F', and F' * F^k/k! expanded in powers of F gives the
production-matrix identity. The graph part follows from the general part with b = connectedCount,
where connectedCount 1 = 1 because the only valid 1 x 1 matrix is the entry 2.
-/

namespace OMA.S_oeis_a307804.Pf

open PowerSeries Finset OMA.S_oeis_a307804

lemma coeff_F (b : ℕ → ℚ) (n : ℕ) :
    coeff n (F b) = (if n = 0 then 0 else b n) / (n.factorial : ℚ) := by
  simp only [F, egf, coeff_mk]

lemma constF (b : ℕ → ℚ) : constantCoeff (F b) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_F]
  simp

lemma ec_inj {f g : S} (h : ∀ n, ec f n = ec g n) : f = g := by
  ext n
  have h1 := h n
  unfold ec at h1
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hn h1

lemma ec_mul (f g : S) (m : ℕ) :
    ec (f * g) m = ∑ i ∈ range (m+1), (m.choose i : ℚ) * ec f i * ec g (m - i) := by
  unfold ec
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have h := Nat.choose_mul_factorial_mul_factorial hi'
  have hq : ((m.choose i : ℕ) : ℚ) * (i.factorial : ℚ) * ((m - i).factorial : ℚ)
      = (m.factorial : ℚ) := by
    exact_mod_cast h
  rw [← hq]
  ring

lemma ec_succ (P : S) (m : ℕ) : ec P (m+1) = ec (derivative ℚ P) m := by
  unfold ec
  rw [coeff_derivative, Nat.factorial_succ]
  push_cast
  ring

lemma ec_X_mul_deriv (P : S) (n : ℕ) : ec (X * derivative ℚ P) n = (n : ℚ) * ec P n := by
  unfold ec
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative, Nat.factorial_succ]
    push_cast
    ring

lemma ec_sub (f g : S) (n : ℕ) : ec (f - g) n = ec f n - ec g n := by
  unfold ec
  rw [map_sub]
  ring

lemma ec_C_mul (c : ℚ) (f : S) (n : ℕ) : ec (C c * f) n = c * ec f n := by
  unfold ec
  rw [coeff_C_mul]
  ring

lemma ec_F (b : ℕ → ℚ) (n : ℕ) : ec (F b) n = if n = 0 then 0 else b n := by
  unfold ec
  rw [coeff_F]
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma ec_dF (b : ℕ → ℚ) (i : ℕ) : ec (derivative ℚ (F b)) i = b (i+1) := by
  rw [← ec_succ, ec_F]
  simp

lemma F_eq (b : ℕ → ℚ) : ∃ G : S, F b = X * G := X_dvd_iff.mpr (constF b)

lemma coeff_Fpow_lt (b : ℕ → ℚ) {m k : ℕ} (h : m < k) : coeff m (F b ^ k) = 0 := by
  obtain ⟨G, hG⟩ := F_eq b
  rw [hG, mul_pow, coeff_X_pow_mul', if_neg (show ¬ k ≤ m by omega)]

lemma coeff_Fpow_self (b : ℕ → ℚ) (hb : b 1 = 1) (k : ℕ) : coeff k (F b ^ k) = 1 := by
  obtain ⟨G, hG⟩ := F_eq b
  have h1 : constantCoeff G = 1 := by
    have h2 := coeff_F b (0+1)
    rw [hG, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at h2
    rw [h2]
    simp [hb]
  rw [hG, mul_pow, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, map_pow, h1, one_pow]

lemma ec_col (b : ℕ → ℚ) (k n : ℕ) :
    ec (col b k) n = (n.factorial : ℚ) * ((k.factorial : ℚ)⁻¹ * coeff n (F b ^ k)) := by
  unfold ec col
  rw [coeff_C_mul]

lemma ec_col_lt (b : ℕ → ℚ) {m k : ℕ} (h : m < k) : ec (col b k) m = 0 := by
  rw [ec_col, coeff_Fpow_lt b h]
  simp

lemma deriv_col (b : ℕ → ℚ) (k : ℕ) :
    derivative ℚ (col b (k+1)) = derivative ℚ (F b) * col b k := by
  unfold col
  have hc : ((k.factorial : ℚ))⁻¹ = (((k+1).factorial : ℚ))⁻¹ * ((k:ℚ)+1) := by
    rw [Nat.factorial_succ]
    push_cast
    have : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [Derivation.leibniz, derivative_pow, derivative_C, smul_zero, add_zero, hc, map_mul,
    smul_eq_mul, Nat.add_sub_cancel]
  have h2 : (C ((k:ℚ)+1) : S) = ((k + 1 : ℕ) : S) := by simp
  rw [h2]
  ring

lemma F_mul_col (b : ℕ → ℚ) (k : ℕ) : F b * col b k = C ((k:ℚ)+1) * col b (k+1) := by
  unfold col
  have hc : ((k.factorial : ℚ))⁻¹ = ((k:ℚ)+1) * (((k+1).factorial : ℚ))⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    have : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [hc, map_mul, pow_succ]
  ring

lemma table_eq (b : ℕ → ℚ) : ∀ k n, table b n k = ec (col b k) n := by
  intro k
  induction k with
  | zero =>
    intro n
    cases n with
    | zero => rw [table.eq_1]; simp [ec, col]
    | succ m => rw [table.eq_2]; simp [ec, col, coeff_one]
  | succ k ih =>
    intro n
    cases n with
    | zero =>
      rw [table.eq_1, if_neg (Nat.succ_ne_zero k), ec_col_lt b (Nat.succ_pos k)]
    | succ m =>
      rw [table.eq_3, ec_succ, deriv_col, ec_mul]
      refine sum_congr rfl (fun i _ => ?_)
      rw [ec_dF, ih]

lemma part_a (b : ℕ → ℚ) (hb : b 1 = 1) : ∀ n, table b n n = 1 := by
  intro n
  rw [table_eq, ec_col, coeff_Fpow_self b hb]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

noncomputable def A (b : ℕ → ℚ) : S := PowerSeries.mk (fun j => aux b (j-1) / (j.factorial : ℚ))

lemma aux_zero (b : ℕ → ℚ) : aux b 0 = 0 := by
  rw [aux, if_pos rfl]

lemma ec_A (b : ℕ → ℚ) (j : ℕ) : ec (A b) j = aux b (j-1) := by
  unfold ec A
  rw [coeff_mk]
  have : (j.factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma aux_key (b : ℕ → ℚ) (n : ℕ) :
    (∑ j ∈ Icc 1 (n-1), if h : j < n then ((n+1).choose (j+1):ℚ)*b (n-j+1)*aux b j else 0)
      + aux b n = n * b (n+1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have he : Icc 1 (0 - 1) = (∅ : Finset ℕ) := by decide
    rw [he, sum_empty, aux_zero]
    simp
  · have hn0 : n ≠ 0 := by omega
    rw [aux, if_neg hn0]
    ring

lemma A_mul_dF (b : ℕ → ℚ) (hb : b 1 = 1) :
    A b * derivative ℚ (F b) = X * derivative ℚ (F b) - F b := by
  apply ec_inj
  intro N
  rw [ec_sub, ec_X_mul_deriv, ec_mul, ec_F]
  simp only [ec_A, ec_dF]
  cases N with
  | zero => simp [aux_zero]
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n), sum_range_succ', sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.zero_sub, aux_zero, mul_zero, zero_mul, add_zero,
      Nat.choose_self, Nat.sub_self, zero_add, hb, Nat.cast_one, one_mul, mul_one,
      Nat.add_sub_add_right]
    have hs : ∑ i ∈ range n, ((n+1).choose (i+1) : ℚ) * aux b i * b (n - i + 1)
        = ∑ j ∈ Icc 1 (n-1), if h : j < n then ((n+1).choose (j+1):ℚ)*b (n-j+1)*aux b j
            else 0 := by
      symm
      rw [← sum_subset (s₁ := Icc 1 (n-1)) (s₂ := range n) ?_ ?_]
      · refine sum_congr rfl (fun j hj => ?_)
        rw [mem_Icc] at hj
        rw [dif_pos (show j < n by omega)]
        ring
      · intro j hj
        simp only [mem_Icc, mem_range] at hj ⊢
        omega
      · intro x hx hx'
        simp only [mem_Icc, mem_range, not_and_or, not_le] at hx hx'
        have : x = 0 := by omega
        subst this
        simp [aux_zero]
    rw [hs, Nat.cast_succ]
    linear_combination aux_key b n

lemma colrec_ec (b : ℕ → ℚ) (hb : b 1 = 1) (k n : ℕ) :
    ((n:ℚ) - (k+1)) * ec (col b (k+1)) n
      = ∑ i ∈ range (n+1), (n.choose i : ℚ) * aux b (i-1) * ec (col b (k+1)) (n - i + 1) := by
  have h1 : A b * derivative ℚ (col b (k+1))
      = X * derivative ℚ (col b (k+1)) - C ((k:ℚ)+1) * col b (k+1) := by
    rw [deriv_col, ← F_mul_col]
    rw [show A b * (derivative ℚ (F b) * col b k) = (A b * derivative ℚ (F b)) * col b k by ring,
      A_mul_dF b hb]
    ring
  have h2 := congrArg (fun P => ec P n) h1
  rw [ec_mul, ec_sub, ec_X_mul_deriv, ec_C_mul] at h2
  simp only [ec_A, ← ec_succ] at h2
  rw [h2]
  ring

lemma part_b (b : ℕ → ℚ) (hb : b 1 = 1) : ∀ n k, 0 < k → k < n → table b n k =
    (∑ j∈Icc 2 (n-k+1), aux b (j-1)*(n.choose j:ℚ)*table b (n-j+1) k)/((n:ℚ)-k) := by
  intro n k hk hkn
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [table_eq]
  have hlt : ((k + 1 : ℕ) : ℚ) < n := by exact_mod_cast hkn
  have hne : (n:ℚ) - ((k+1 : ℕ) : ℚ) ≠ 0 := by linarith
  rw [eq_div_iff hne]
  have key := colrec_ec b hb k n
  rw [← sum_subset (s₁ := Icc 2 (n-(k+1)+1)) (s₂ := range (n+1)) ?_ ?_] at key
  · rw [show ec (col b (k+1)) n * ((n:ℚ) - ((k+1:ℕ):ℚ))
        = ((n:ℚ) - (k+1)) * ec (col b (k+1)) n by push_cast; ring, key]
    exact sum_congr rfl (fun j _ => by ring)
  · intro j hj
    simp only [mem_Icc, mem_range] at hj ⊢
    omega
  · intro x hx hx'
    simp only [mem_Icc, mem_range, not_and_or, not_le] at hx hx'
    rcases hx' with h | h
    · have h0 : x - 1 = 0 := by omega
      rw [h0, aux_zero]
      ring
    · rw [ec_col_lt b (show n - x + 1 < k + 1 by omega)]
      ring

lemma hasSubstF (b : ℕ → ℚ) : HasSubst (F b) := HasSubst.of_constantCoeff_zero' (constF b)

lemma rate_subst (b : ℕ → ℚ) (hb : b 1 = 1) :
    (subst (F b) (rate b hb) : S) = derivative ℚ (F b) := by
  unfold rate
  rw [subst_comp_subst_apply (HasSubst.substInvOfIsUnit _ _) (hasSubstF b),
    subst_substInvOfIsUnit_left _ (constF b), X_subst]

lemma coeff_substF (b : ℕ → ℚ) (R : S) (n : ℕ) :
    coeff n (subst (F b) R : S) = ∑ d ∈ range (n+1), coeff d R * coeff n (F b ^ d) := by
  rw [coeff_subst' (hasSubstF b)]
  simp only [smul_eq_mul]
  rw [finsum_eq_sum_of_support_subset]
  intro d hd
  simp only [Function.mem_support, ne_eq] at hd
  simp only [coe_range, Set.mem_Iio]
  by_contra hcon
  apply hd
  rw [coeff_Fpow_lt b (show n < d by omega), mul_zero]

lemma prod_ec (b : ℕ → ℚ) (hb : b 1 = 1) (n k : ℕ) :
    ec (col b (k+1)) (n+1)
      = ∑ j ∈ Icc k n, (j.choose k : ℚ) * ec (rate b hb) (j-k) * ec (col b j) n := by
  rw [ec_succ, deriv_col, ← rate_subst b hb]
  have h1 : (subst (F b) (rate b hb) : S) * col b k
      = C ((k.factorial : ℚ)⁻¹) * (subst (F b) (rate b hb * X ^ k) : S) := by
    rw [subst_mul (hasSubstF b), subst_pow (hasSubstF b), subst_X (hasSubstF b)]
    unfold col
    ring
  rw [h1, ec_C_mul]
  simp only [ec_col]
  unfold ec
  rw [coeff_substF, mul_sum, mul_sum]
  simp only [coeff_mul_X_pow']
  rw [← sum_subset (s₁ := Icc k n) (s₂ := range (n+1)) ?_ ?_]
  · refine sum_congr rfl (fun j hj => ?_)
    rw [mem_Icc] at hj
    rw [if_pos hj.1]
    have h := Nat.choose_mul_factorial_mul_factorial hj.1
    have hq : (j.choose k : ℚ) * (k.factorial : ℚ) * ((j-k).factorial : ℚ)
        = (j.factorial : ℚ) := by
      exact_mod_cast h
    rw [← hq]
    have h1 : (j.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj.1).ne'
    have h2 : (k.factorial : ℚ) ≠ 0 := by positivity
    have h3 : ((j-k).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  · intro j hj
    simp only [mem_Icc, mem_range] at hj ⊢
    omega
  · intro x hx hx'
    simp only [mem_Icc, mem_range, not_and_or, not_le] at hx hx'
    rw [if_neg (show ¬ k ≤ x by omega)]
    ring

lemma part_c (b : ℕ → ℚ) (hb : b 1 = 1) : ∀ n k, table b (n+1) (k+1) = ∑ j∈Icc k n,
    (j.choose k:ℚ)*inverseEuler b hb (j-k)*table b n j := by
  intro n k
  simp only [table_eq, inverseEuler]
  exact prod_ec b hb n k

lemma cc1 : connectedCount 1 = 1 := by
  unfold connectedCount
  rw [if_neg one_ne_zero, Nat.cast_eq_one, Finset.card_eq_one]
  refine ⟨fun _ _ => 2, ?_⟩
  ext G
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Regular, Connected,
    Fin.sum_univ_one]
  constructor
  · rintro ⟨⟨h1, _⟩, _⟩
    funext i j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    show G i 0 = 2
    exact Fin.ext ((h1 i).trans rfl)
  · rintro rfl
    refine ⟨⟨fun i => rfl, fun j => rfl⟩, fun A hA hne => absurd ?_ hne⟩
    obtain ⟨y, hy⟩ := hA
    exact eq_univ_of_forall (fun x => by rwa [Subsingleton.elim x y])

end OMA.S_oeis_a307804.Pf

open OMA.S_oeis_a307804 OMA.S_oeis_a307804.Pf

theorem OMA.solution : type_of% @OMA.S_oeis_a307804.main := by
  refine ⟨fun b hb => ⟨part_a b hb, part_b b hb, part_c b hb⟩, cc1, ?_⟩
  have hg : ∀ n k, graphEntry n k = table connectedCount n k := fun n k => by
    rw [graphEntry, table_eq]
  simp only [hg]
  exact ⟨part_a _ cc1, part_b _ cc1, part_c _ cc1⟩
