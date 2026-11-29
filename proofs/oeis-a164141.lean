import OMAStatements.S_oeis_a164141

namespace A164141

noncomputable section

open PowerSeries LaurentPolynomial OMA.S_oeis_a164141

/-! ### 1. LaurentPolynomial coefficient helpers -/

lemma single_mul_coeff (a : ℤ) (r : ℚ) (p : ℚ[T;T⁻¹]) (m : ℤ) :
    (AddMonoidAlgebra.single a r * p).coeff m = r * p.coeff (m - a) := by
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_eq_single (m - a)]
  · simp
  · intro m₂ _ hm₂
    have hne : a + m₂ ≠ m := by omega
    simp [hne]
  · intro _; simp

lemma T_mul_coeff (d : ℤ) (p : ℚ[T;T⁻¹]) (m : ℤ) :
    (T d * p).coeff m = p.coeff (m - d) := by
  change (AddMonoidAlgebra.single d (1 : ℚ) * p).coeff m = _
  rw [single_mul_coeff, one_mul]

lemma C_mul_coeff (r : ℚ) (p : ℚ[T;T⁻¹]) (m : ℤ) :
    (LaurentPolynomial.C r * p).coeff m = r * p.coeff m := by
  change (AddMonoidAlgebra.single (0 : ℤ) r * p).coeff m = _
  rw [single_mul_coeff, sub_zero]

lemma T_coeff (d m : ℤ) :
    (T d : ℚ[T;T⁻¹]).coeff m = if d = m then 1 else 0 := by
  change (AddMonoidAlgebra.single d (1 : ℚ)).coeff m = _
  rw [AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply]

lemma C_coeff (r : ℚ) (m : ℤ) :
    (LaurentPolynomial.C r : ℚ[T;T⁻¹]).coeff m = if m = 0 then r else 0 := by
  change (AddMonoidAlgebra.single (0 : ℤ) r).coeff m = _
  rw [AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply, eq_comm]

/-! ### 2. Combinatorial transfer matrix and bivariate GF -/

def toList (n : ℕ) (s : Fin n → Bool) : List Bool := (List.finRange n).map s

def diff (l : List Bool) : ℤ := (cnt001 l : ℤ) - (cnt010 l : ℤ)

def stepDiff (a b c : Bool) : ℤ :=
  if a = false ∧ b = false ∧ c = true then 1
  else if a = false ∧ b = true ∧ c = false then -1
  else 0

lemma diff_cons3 (a b c : Bool) (rest : List Bool) :
    diff (a :: b :: c :: rest) = stepDiff a b c + diff (b :: c :: rest) := by
  unfold diff stepDiff
  rw [cnt001, cnt010]
  cases a <;> cases b <;> cases c <;> simp <;> omega

lemma toList_cons {n : ℕ} (b : Bool) (s : Fin n → Bool) :
    toList (n + 1) (Fin.cons b s) = b :: toList n s := by
  simp [toList, List.finRange_succ, Function.comp_def]

lemma toList_two {n : ℕ} (s : Fin (n + 2) → Bool) :
    toList (n + 2) s = s 0 :: s (Fin.succ 0) :: toList n (fun i => s i.succ.succ) := by
  have h1 : s = Fin.cons (s 0) (fun i => s i.succ) := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp
  have h2 : (fun i : Fin (n + 1) => s i.succ) =
      Fin.cons (s (Fin.succ 0)) (fun i => s i.succ.succ) := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp
  conv_lhs => rw [h1, toList_cons, h2, toList_cons]

def w (n : ℕ) (b0 b1 : Bool) : ℚ[T;T⁻¹] :=
  ∑ s ∈ (Finset.univ : Finset (Fin (n + 2) → Bool)).filter
      (fun s => s 0 = b0 ∧ s (Fin.succ 0) = b1),
    T (diff (toList (n + 2) s))

lemma w_zero (b0 b1 : Bool) : w 0 b0 b1 = 1 := by
  unfold w
  have hfilt : ((Finset.univ : Finset (Fin 2 → Bool)).filter
      (fun s => s 0 = b0 ∧ s (Fin.succ 0) = b1)) = {Fin.cons b0 (fun _ => b1)} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h0, h1⟩
      ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simpa using h0
      · have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        simpa using h1
    · intro h
      subst h
      simp
  rw [hfilt, Finset.sum_singleton]
  have hl : toList 2 (Fin.cons b0 (fun _ : Fin 1 => b1)) = [b0, b1] := by
    simp [toList, List.finRange_succ, Fin.cons_zero]
  rw [hl]
  simp [diff, cnt001, cnt010]

lemma w_succ (n : ℕ) (b0 b1 : Bool) :
    w (n + 1) b0 b1 =
      T (stepDiff b0 b1 false) * w n b1 false +
      T (stepDiff b0 b1 true) * w n b1 true := by
  unfold w
  have hbij :
      (∑ s ∈ (Finset.univ : Finset (Fin (n + 3) → Bool)).filter
          (fun s => s 0 = b0 ∧ s (Fin.succ 0) = b1),
        (T (diff (toList (n + 3) s)) : ℚ[T;T⁻¹])) =
      (∑ s' ∈ (Finset.univ : Finset (Fin (n + 2) → Bool)).filter (fun s' => s' 0 = b1),
        (T (diff (b0 :: toList (n + 2) s')) : ℚ[T;T⁻¹])) := by
    symm
    apply Finset.sum_bij (fun (s' : Fin (n + 2) → Bool) _ => (Fin.cons b0 s' : Fin (n + 3) → Bool))
    · intro s' hs'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
      exact ⟨Fin.cons_zero _ _, by simpa [Fin.cons_succ] using hs'⟩
    · intro s1 _ s2 _ h
      ext i
      have := congr_fun h i.succ
      simpa [Fin.cons_succ] using this
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨fun i => s i.succ, ?_, ?_⟩
      · simpa using hs.2
      · ext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simpa using hs.1.symm
        · simp
    · intro s' _
      rw [toList_cons]
  rw [hbij]
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Fin (n + 2) → Bool)).filter (fun s' => s' 0 = b1))
    (fun s' => s' (Fin.succ 0) = false)]
  simp only [Finset.filter_filter, Bool.not_eq_false]
  have branch (b2 : Bool) :
      (∑ s' ∈ (Finset.univ : Finset (Fin (n + 2) → Bool)).filter
          (fun s' => s' 0 = b1 ∧ s' (Fin.succ 0) = b2),
        (T (diff (b0 :: toList (n + 2) s')) : ℚ[T;T⁻¹])) =
      (T (stepDiff b0 b1 b2) : ℚ[T;T⁻¹]) *
        (∑ s' ∈ (Finset.univ : Finset (Fin (n + 2) → Bool)).filter
            (fun s' => s' 0 = b1 ∧ s' (Fin.succ 0) = b2),
          (T (diff (toList (n + 2) s')) : ℚ[T;T⁻¹])) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s' hs'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs'
    rw [toList_two s', hs'.1, hs'.2, diff_cons3, LaurentPolynomial.T_add]
  rw [branch false, branch true]

def F (b0 b1 : Bool) : (ℚ[T;T⁻¹])⟦X⟧ :=
  PowerSeries.mk fun n => if n < 2 then 0 else w (n - 2) b0 b1

lemma coeff_X_mul_eq {R : Type*} [Semiring R] (p : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n + 1) (X * p) = PowerSeries.coeff n p := by
  simp

lemma coeff_X_mul_zero {R : Type*} [Semiring R] (p : R⟦X⟧) :
    PowerSeries.coeff 0 (X * p) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]

lemma F_eq (b0 b1 : Bool) :
    F b0 b1 = (X : (ℚ[T;T⁻¹])⟦X⟧) ^ 2 +
      X * (PowerSeries.C (T (stepDiff b0 b1 false)) * F b1 false +
           PowerSeries.C (T (stepDiff b0 b1 true)) * F b1 true) := by
  ext n : 1
  rcases n with _ | _ | n
  · simp [F]
  · simp [F, PowerSeries.coeff_X_pow]
  · rcases n with _ | n
    · simp [F, w_zero, PowerSeries.coeff_X_pow]
    · have h2 : ¬ (n + 3 < 2) := by omega
      have h1 : ¬ (n + 2 < 2) := by omega
      simp only [F, map_add, PowerSeries.coeff_mk, if_neg h2,
        show n + 3 - 2 = n + 1 by omega]
      have hx2 : (PowerSeries.coeff (n + 3)) ((X : (ℚ[T;T⁻¹])⟦X⟧) ^ 2) = 0 := by
        rw [PowerSeries.coeff_X_pow]; simp
      rw [hx2, zero_add, coeff_X_mul_eq, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_neg h1, if_neg h1,
        show n + 2 - 2 = n by omega]
      exact w_succ n b0 b1

def G : (ℚ[T;T⁻¹])⟦X⟧ :=
  PowerSeries.mk fun n => ∑ s : Fin n → Bool, T (diff (toList n s))

lemma G_eq :
    G = 1 + 2 * X + F false false + F false true + F true false + F true true := by
  ext n : 1
  rcases n with _ | _ | n
  · simp only [G, F, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    simp [toList, diff, cnt001, cnt010, LaurentPolynomial.T_zero]
  · have h2x : PowerSeries.coeff 1 ((2 : (ℚ[T;T⁻¹])⟦X⟧) * X) = 2 := by
      rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      simp
    simp only [G, F, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_one, h2x]
    have h1 : ∀ s : Fin 1 → Bool, T (diff (toList 1 s)) = (1 : ℚ[T;T⁻¹]) := by
      intro s
      have hfr : List.finRange 1 = [0] := by decide
      have hl : toList 1 s = [s 0] := by simp [toList, hfr]
      rw [hl]
      simp [diff, cnt001, cnt010]
    simp [h1]
  · have h2 : ¬ (n + 2 < 2) := by omega
    have hx0 : (PowerSeries.coeff (n + 2)) (1 : (ℚ[T;T⁻¹])⟦X⟧) = 0 := by
      rw [PowerSeries.coeff_one]; simp
    have hx1 : (PowerSeries.coeff (n + 2)) ((2 : (ℚ[T;T⁻¹])⟦X⟧) * X) = 0 := by
      rw [← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]; simp
    simp only [G, F, map_add, PowerSeries.coeff_mk, hx0, hx1, zero_add, if_neg h2,
      show n + 1 + 1 - 2 = n by omega]
    unfold w
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin (n + 2) → Bool => s 0 = false)]
    have hsplit (b0 : Bool) :
        (∑ s ∈ (Finset.univ : Finset (Fin (n + 2) → Bool)).filter (fun s => s 0 = b0),
          (T (diff (toList (n + 2) s)) : ℚ[T;T⁻¹])) =
        (∑ s ∈ (Finset.univ : Finset (Fin (n + 2) → Bool)).filter
            (fun s => s 0 = b0 ∧ s (Fin.succ 0) = false),
          (T (diff (toList (n + 2) s)) : ℚ[T;T⁻¹])) +
        (∑ s ∈ (Finset.univ : Finset (Fin (n + 2) → Bool)).filter
            (fun s => s 0 = b0 ∧ s (Fin.succ 0) = true),
          (T (diff (toList (n + 2) s)) : ℚ[T;T⁻¹])) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun s => s (Fin.succ 0) = false)]
      rw [Finset.filter_filter, Finset.filter_filter]
      simp only [Bool.not_eq_false]
    simp only [Bool.not_eq_false]
    rw [hsplit false, hsplit true]
    ring

lemma coeff_G_zero (n : ℕ) :
    ((PowerSeries.coeff n G).coeff 0 : ℚ) = (a164141 n : ℚ) := by
  simp only [G, PowerSeries.coeff_mk, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ s : Fin n → Bool,
      ((T (diff (toList n s)) : ℚ[T;T⁻¹]).coeff 0) =
        if cnt001 (toList n s) = cnt010 (toList n s) then 1 else 0 := by
    intro s
    rw [T_coeff]
    have hiff : diff (toList n s) = 0 ↔ cnt001 (toList n s) = cnt010 (toList n s) := by
      unfold diff; omega
    simp [hiff]
  simp_rw [hterm]
  unfold a164141 toList
  rw [Finset.sum_boole]

/-! ### 3. Rational GF equation D_ser * G = N_ser -/

lemma CT_mul_CT (a b : ℤ) :
    PowerSeries.C (T a : ℚ[T;T⁻¹]) * PowerSeries.C (T b) = PowerSeries.C (T (a + b)) := by
  rw [← map_mul, ← LaurentPolynomial.T_add]

lemma CT_zero : PowerSeries.C (T (0 : ℤ) : ℚ[T;T⁻¹]) = 1 := by
  rw [LaurentPolynomial.T_zero, map_one]

def B_poly : ℚ⟦X⟧ := 1 - 2 * X + X ^ 2 - 2 * X ^ 3 + 2 * X ^ 4
def R_poly : ℚ⟦X⟧ := X ^ 2 - 2 * X ^ 3 + X ^ 4
def Q_poly : ℚ⟦X⟧ := X ^ 4
def N0_poly : ℚ⟦X⟧ := 1 + X ^ 2 - 2 * X ^ 3
def Nm1_poly : ℚ⟦X⟧ := -X ^ 2 + X ^ 3
def Np1_poly : ℚ⟦X⟧ := X ^ 3

def lift : ℚ⟦X⟧ →+* (ℚ[T;T⁻¹])⟦X⟧ :=
  PowerSeries.map (LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹])

def D_ser : (ℚ[T;T⁻¹])⟦X⟧ :=
  lift B_poly - PowerSeries.C (T (-1)) * lift R_poly - PowerSeries.C (T 1) * lift Q_poly

def N_ser : (ℚ[T;T⁻¹])⟦X⟧ :=
  lift N0_poly + PowerSeries.C (T (-1)) * lift Nm1_poly + PowerSeries.C (T 1) * lift Np1_poly

lemma D_mul_G : D_ser * G = N_ser := by
  have h00 := F_eq false false
  have h01 := F_eq false true
  have h10 := F_eq true false
  have h11 := F_eq true true
  simp only [stepDiff] at h00 h01 h10 h11
  norm_num [LaurentPolynomial.T_zero] at h00 h01 h10 h11
  have hG := G_eq
  have hlX : lift X = (X : (ℚ[T;T⁻¹])⟦X⟧) := by
    unfold lift; simp [PowerSeries.map_X]
  have hD : D_ser =
      (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + 2 * X ^ 4) -
      PowerSeries.C (T (-1)) * (X ^ 2 - 2 * X ^ 3 + X ^ 4) -
      PowerSeries.C (T 1) * X ^ 4 := by
    unfold D_ser B_poly R_poly Q_poly
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, hlX]
  have hN : N_ser =
      (1 + X ^ 2 - 2 * X ^ 3) +
      PowerSeries.C (T (-1)) * (-X ^ 2 + X ^ 3) +
      PowerSeries.C (T 1) * X ^ 3 := by
    unfold N_ser N0_poly Nm1_poly Np1_poly
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat, hlX]
  rw [hD, hN]
  set F00 := F false false
  set F01 := F false true
  set F10 := F true false
  set F11 := F true true
  set t1 : (ℚ[T;T⁻¹])⟦X⟧ := PowerSeries.C (T 1)
  set tm1 : (ℚ[T;T⁻¹])⟦X⟧ := PowerSeries.C (T (-1))
  have ht : t1 * tm1 = 1 := by
    change PowerSeries.C (T 1 : ℚ[T;T⁻¹]) * PowerSeries.C (T (-1)) = 1
    rw [CT_mul_CT, show (1 : ℤ) + -1 = 0 by omega, CT_zero]
  have e00 : (1 - X) * F00 = X ^ 2 + X * t1 * F01 := by
    linear_combination h00
  have e11 : (1 - X) * F11 = X ^ 2 + X * F10 := by
    linear_combination h11
  have e10 : (1 - X) * F10 = X ^ 2 + X * (1 - X + X * t1) * F01 := by
    linear_combination (1 - X) * h10 + X * e00
  have e01 : ((1 - X) ^ 2 - X ^ 2 * ((1 - X) * tm1 + X) * (1 - X + X * t1)) * F01 =
      X ^ 2 * (1 - X) + X ^ 3 * ((1 - X) * tm1 + X) := by
    linear_combination (1 - X) ^ 2 * h01 + (1 - X) * X * e11 + X * ((1 - X) * tm1 + X) * e10
  have eG : (1 - X) ^ 2 * G = 1 + (1 - X + X * t1) * F01 := by
    linear_combination (1 - X) ^ 2 * hG + (1 - X) * e00 + (1 - X) * e11 + e10
  have hDD : (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + 2 * X ^ 4) -
      tm1 * (X ^ 2 - 2 * X ^ 3 + X ^ 4) - t1 * X ^ 4 =
      (1 - X) ^ 2 - X ^ 2 * ((1 - X) * tm1 + X) * (1 - X + X * t1) := by
    linear_combination (X ^ 3 - X ^ 4) * ht
  rw [hDD]
  set DD := (1 - X) ^ 2 - X ^ 2 * ((1 - X) * tm1 + X) * (1 - X + X * t1)
  have h1mx_unit : IsUnit ((1 - X) ^ 2 : (ℚ[T;T⁻¹])⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  apply h1mx_unit.mul_left_cancel
  calc (1 - X) ^ 2 * (DD * G)
      = DD * ((1 - X) ^ 2 * G) := by ring
    _ = DD * (1 + (1 - X + X * t1) * F01) := by rw [eG]
    _ = DD + (1 - X + X * t1) * (DD * F01) := by ring
    _ = DD + (1 - X + X * t1) * (X ^ 2 * (1 - X) + X ^ 3 * ((1 - X) * tm1 + X)) := by rw [e01]
    _ = (1 - X) ^ 2 * ((1 + X ^ 2 - 2 * X ^ 3) + tm1 * (-X ^ 2 + X ^ 3) + t1 * X ^ 3) := by
        dsimp [DD]
        linear_combination (-X ^ 3 + 2 * X ^ 4 - X ^ 5) * ht

/-! ### 4. Square root of D4, factorization of D_ser, and [T^0] extraction -/

def D4_poly : ℚ⟦X⟧ := (1 - 2 * X) * (1 + X ^ 2 - 2 * X ^ 3)

def sqrtCoeff (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
      (f (n + 1) - ∑ i ∈ (Finset.Icc 1 n).attach,
        sqrtCoeff f i.1 * sqrtCoeff f (n + 1 - i.1)) / 2
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le (Finset.mem_Icc.mp i.2).2
  · have hi : 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
    omega

lemma sqrtCoeff_sq (f : ℕ → ℚ) (hf0 : f 0 = 1) :
    PowerSeries.mk (sqrtCoeff f) * PowerSeries.mk (sqrtCoeff f) = PowerSeries.mk f := by
  ext n
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (PowerSeries.mk (sqrtCoeff f)) *
      PowerSeries.coeff j (PowerSeries.mk (sqrtCoeff f))),
    PowerSeries.coeff_mk]
  simp only [PowerSeries.coeff_mk]
  rcases n with _ | n
  · simp [sqrtCoeff, hf0]
  · rw [Finset.sum_range_succ, Finset.range_eq_Ico]
    have hsplit : ∑ x ∈ Finset.Ico 0 (n + 1), sqrtCoeff f x * sqrtCoeff f (n + 1 - x) =
        sqrtCoeff f 0 * sqrtCoeff f (n + 1) +
        ∑ x ∈ Finset.Icc 1 n, sqrtCoeff f x * sqrtCoeff f (n + 1 - x) := by
      have hIco : Finset.Ico 0 (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hIco, Finset.sum_insert (by simp)]
      simp
    rw [hsplit]
    have h0 : sqrtCoeff f 0 = 1 := by simp [sqrtCoeff]
    have hn : sqrtCoeff f (n + 1) =
        (f (n + 1) - ∑ i ∈ Finset.Icc 1 n, sqrtCoeff f i * sqrtCoeff f (n + 1 - i)) / 2 := by
      conv_lhs => rw [sqrtCoeff]
      rw [Finset.sum_attach (Finset.Icc 1 n) (fun i => sqrtCoeff f i * sqrtCoeff f (n + 1 - i))]
    simp only [Nat.sub_self, h0, one_mul, mul_one]
    rw [hn]
    ring

def S4_ser : ℚ⟦X⟧ := PowerSeries.mk (sqrtCoeff (fun k => PowerSeries.coeff k D4_poly))

lemma S4_sq : S4_ser * S4_ser = D4_poly := by
  have h0 : PowerSeries.coeff 0 D4_poly = 1 := by
    simp [D4_poly, PowerSeries.coeff_zero_eq_constantCoeff]
  have h := sqrtCoeff_sq (fun k => PowerSeries.coeff k D4_poly) h0
  have hmk : PowerSeries.mk (fun k => PowerSeries.coeff k D4_poly) = D4_poly := by
    ext k; simp
  simpa [S4_ser, hmk] using h

lemma S4_const : PowerSeries.constantCoeff S4_ser = 1 := by
  unfold S4_ser
  rw [PowerSeries.constantCoeff_mk, sqrtCoeff]

def S_ser : ℚ⟦X⟧ := (1 - X) * S4_ser

lemma S_sq : S_ser * S_ser = B_poly ^ 2 - 4 * Q_poly * R_poly := by
  have h1 : S_ser * S_ser = (1 - X) ^ 2 * (S4_ser * S4_ser) := by
    unfold S_ser; ring
  rw [h1, S4_sq]
  unfold D4_poly B_poly Q_poly R_poly
  ring

def BS_ser : ℚ⟦X⟧ := B_poly + S_ser

lemma BS_isUnit : IsUnit BS_ser := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hB : PowerSeries.constantCoeff B_poly = 1 := by simp [B_poly]
  have hS : PowerSeries.constantCoeff S_ser = 1 := by
    simp [S_ser, S4_const]
  simp [BS_ser, hB, hS]

def BS_inv : ℚ⟦X⟧ := ↑(BS_isUnit.unit⁻¹ : (ℚ⟦X⟧)ˣ)

lemma BS_mul_inv : BS_ser * BS_inv = 1 := BS_isUnit.unit.mul_inv

def u_ser : ℚ⟦X⟧ := 2 * Q_poly * BS_inv
def ym_ser : ℚ⟦X⟧ := 2 * R_poly * BS_inv

lemma u_const : PowerSeries.constantCoeff u_ser = 0 := by
  have hQ : PowerSeries.constantCoeff Q_poly = 0 := by simp [Q_poly]
  simp [u_ser, hQ]

lemma ym_const : PowerSeries.constantCoeff ym_ser = 0 := by
  have hR : PowerSeries.constantCoeff R_poly = 0 := by simp [R_poly]
  simp [ym_ser, hR]

lemma W_isUnit : IsUnit (1 - lift u_ser * PowerSeries.C (T 1)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hu : PowerSeries.constantCoeff (lift u_ser) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    rw [lift, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, u_const, map_zero]
  simp only [map_sub, map_one, map_mul, hu, zero_mul, sub_zero]
  exact isUnit_one

lemma U_isUnit : IsUnit (1 - lift ym_ser * PowerSeries.C (T (-1))) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have hym : PowerSeries.constantCoeff (lift ym_ser) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    rw [lift, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, ym_const, map_zero]
  simp only [map_sub, map_one, map_mul, hym, zero_mul, sub_zero]
  exact isUnit_one

def W_ser : (ℚ[T;T⁻¹])⟦X⟧ := ↑(W_isUnit.unit⁻¹ : ((ℚ[T;T⁻¹])⟦X⟧)ˣ)
def U_ser : (ℚ[T;T⁻¹])⟦X⟧ := ↑(U_isUnit.unit⁻¹ : ((ℚ[T;T⁻¹])⟦X⟧)ˣ)
def V_ser : (ℚ[T;T⁻¹])⟦X⟧ := lift ym_ser * PowerSeries.C (T (-1)) * U_ser

lemma W_spec : (1 - lift u_ser * PowerSeries.C (T 1)) * W_ser = 1 := W_isUnit.unit.mul_inv
lemma U_spec : (1 - lift ym_ser * PowerSeries.C (T (-1))) * U_ser = 1 := U_isUnit.unit.mul_inv

def half_q : ℚ⟦X⟧ := PowerSeries.C (1 / 2 : ℚ)

lemma two_mul_half_q : (2 : ℚ⟦X⟧) * half_q = 1 := by
  rw [half_q, ← map_ofNat PowerSeries.C 2, ← map_mul]
  norm_num

lemma D_mul_WV : D_ser * (W_ser + V_ser) = lift S_ser := by
  have hB : BS_ser * (B_poly - S_ser) = 4 * Q_poly * R_poly := by
    unfold BS_ser
    linear_combination -S_sq
  have h1 : B_poly = BS_ser * half_q + 2 * Q_poly * R_poly * BS_inv := by
    have h2 : BS_ser * B_poly = BS_ser * (BS_ser * half_q + 2 * Q_poly * R_poly * BS_inv) := by
      calc BS_ser * B_poly
          = (BS_ser * B_poly) * (2 * half_q) := by rw [two_mul_half_q, mul_one]
        _ = BS_ser * (BS_ser + (B_poly - S_ser)) * half_q := by unfold BS_ser; ring
        _ = (BS_ser * BS_ser + 4 * Q_poly * R_poly) * half_q := by rw [mul_add, hB]
        _ = BS_ser * (BS_ser * half_q) + 2 * Q_poly * R_poly * (2 * half_q) * (BS_ser * BS_inv) := by
            rw [BS_mul_inv]; ring
        _ = BS_ser * (BS_ser * half_q + 2 * Q_poly * R_poly * BS_inv) := by
            rw [two_mul_half_q]; ring
    exact BS_isUnit.mul_left_cancel h2
  have hl2 : lift (2 : ℚ⟦X⟧) = 2 := map_ofNat lift 2
  have hl_half : (2 : (ℚ[T;T⁻¹])⟦X⟧) * lift half_q = 1 := by
    rw [← hl2, ← map_mul, two_mul_half_q, map_one]
  have hD_fact : D_ser = lift (BS_ser * half_q) *
      (1 - lift u_ser * PowerSeries.C (T 1)) *
      (1 - lift ym_ser * PowerSeries.C (T (-1))) := by
    have ht : PowerSeries.C (T (1 : ℤ) : ℚ[T;T⁻¹]) * PowerSeries.C (T (-1 : ℤ)) = 1 := by
      rw [CT_mul_CT, show (1 : ℤ) + -1 = 0 by omega, CT_zero]
    have hlB : lift B_poly = lift (BS_ser * half_q) + lift (2 * Q_poly * R_poly * BS_inv) := by
      rw [← map_add, h1]
    have hlQ : lift BS_ser * lift u_ser = 2 * lift Q_poly := by
      calc lift BS_ser * lift u_ser
          = lift (BS_ser * (2 * Q_poly * BS_inv)) := by rw [← map_mul]; rfl
        _ = lift (2 * Q_poly * (BS_ser * BS_inv)) := by congr 1; ring
        _ = 2 * lift Q_poly := by rw [BS_mul_inv, mul_one, map_mul, hl2]
    have hlR : lift BS_ser * lift ym_ser = 2 * lift R_poly := by
      calc lift BS_ser * lift ym_ser
          = lift (BS_ser * (2 * R_poly * BS_inv)) := by rw [← map_mul]; rfl
        _ = lift (2 * R_poly * (BS_ser * BS_inv)) := by congr 1; ring
        _ = 2 * lift R_poly := by rw [BS_mul_inv, mul_one, map_mul, hl2]
    have h4QR : lift (BS_ser * half_q) * lift u_ser * lift ym_ser =
        lift (2 * Q_poly * R_poly * BS_inv) := by
      calc lift (BS_ser * half_q) * lift u_ser * lift ym_ser
          = lift half_q * (lift BS_ser * lift u_ser) * lift ym_ser := by rw [map_mul]; ring
        _ = lift half_q * (2 * lift Q_poly) * lift (2 * R_poly * BS_inv) := by rw [hlQ]; rfl
        _ = (2 * lift half_q) * lift (2 * Q_poly * R_poly * BS_inv) := by
            simp only [map_mul, hl2]; ring
        _ = lift (2 * Q_poly * R_poly * BS_inv) := by rw [hl_half, one_mul]
    have hl_halfQ : lift (BS_ser * half_q) * lift u_ser = lift Q_poly := by
      calc lift (BS_ser * half_q) * lift u_ser
          = lift half_q * (lift BS_ser * lift u_ser) := by rw [map_mul]; ring
        _ = (2 * lift half_q) * lift Q_poly := by rw [hlQ]; ring
        _ = lift Q_poly := by rw [hl_half, one_mul]
    have hl_halfR : lift (BS_ser * half_q) * lift ym_ser = lift R_poly := by
      calc lift (BS_ser * half_q) * lift ym_ser
          = lift half_q * (lift BS_ser * lift ym_ser) := by rw [map_mul]; ring
        _ = (2 * lift half_q) * lift R_poly := by rw [hlR]; ring
        _ = lift R_poly := by rw [hl_half, one_mul]
    calc D_ser
        = lift B_poly - PowerSeries.C (T (-1)) * lift R_poly - PowerSeries.C (T 1) * lift Q_poly := rfl
      _ = lift (BS_ser * half_q) + lift (2 * Q_poly * R_poly * BS_inv) -
            PowerSeries.C (T (-1)) * lift R_poly - PowerSeries.C (T 1) * lift Q_poly := by rw [hlB]
      _ = lift (BS_ser * half_q) + lift (BS_ser * half_q) * lift u_ser * lift ym_ser *
              (PowerSeries.C (T 1) * PowerSeries.C (T (-1))) -
            PowerSeries.C (T (-1)) * (lift (BS_ser * half_q) * lift ym_ser) -
            PowerSeries.C (T 1) * (lift (BS_ser * half_q) * lift u_ser) := by
          rw [h4QR, ht, mul_one, hl_halfR, hl_halfQ]
      _ = lift (BS_ser * half_q) *
            (1 - lift u_ser * PowerSeries.C (T 1)) *
            (1 - lift ym_ser * PowerSeries.C (T (-1))) := by ring
  rw [hD_fact]
  have h1u : (1 - lift u_ser * PowerSeries.C (T 1)) *
      (1 - lift ym_ser * PowerSeries.C (T (-1))) * (W_ser + V_ser) =
      1 - lift (u_ser * ym_ser) := by
    have ht : PowerSeries.C (T (1 : ℤ) : ℚ[T;T⁻¹]) * PowerSeries.C (T (-1 : ℤ)) = 1 := by
      rw [CT_mul_CT, show (1 : ℤ) + -1 = 0 by omega, CT_zero]
    unfold V_ser
    rw [map_mul]
    linear_combination (1 - lift ym_ser * PowerSeries.C (T (-1))) * W_spec +
      (1 - lift u_ser * PowerSeries.C (T 1)) * lift ym_ser * PowerSeries.C (T (-1)) * U_spec -
      lift u_ser * lift ym_ser * ht
  calc lift (BS_ser * half_q) * (1 - lift u_ser * PowerSeries.C (T 1)) *
        (1 - lift ym_ser * PowerSeries.C (T (-1))) * (W_ser + V_ser)
      = lift (BS_ser * half_q) * ((1 - lift u_ser * PowerSeries.C (T 1)) *
          (1 - lift ym_ser * PowerSeries.C (T (-1))) * (W_ser + V_ser)) := by ring
    _ = lift (BS_ser * half_q) * (1 - lift (u_ser * ym_ser)) := by rw [h1u]
    _ = lift (BS_ser * half_q * (1 - u_ser * ym_ser)) := by
        rw [← map_one lift, ← map_sub, ← map_mul]
    _ = lift S_ser := by
        congr 1
        have hsq : BS_ser * BS_ser - 4 * Q_poly * R_poly = 2 * BS_ser * S_ser := by
          unfold BS_ser
          linear_combination -S_sq
        have hmul : BS_ser * (BS_ser * half_q * (1 - u_ser * ym_ser)) = BS_ser * S_ser := by
          unfold u_ser ym_ser
          calc BS_ser * (BS_ser * half_q * (1 - 2 * Q_poly * BS_inv * (2 * R_poly * BS_inv)))
              = (BS_ser * BS_ser - 4 * Q_poly * R_poly * (BS_ser * BS_inv) * (BS_ser * BS_inv)) * half_q := by ring
            _ = (BS_ser * BS_ser - 4 * Q_poly * R_poly) * half_q := by rw [BS_mul_inv, mul_one, mul_one]
            _ = (2 * BS_ser * S_ser) * half_q := by rw [hsq]
            _ = (2 * half_q) * (BS_ser * S_ser) := by ring
            _ = BS_ser * S_ser := by rw [two_mul_half_q, one_mul]
        exact BS_isUnit.mul_left_cancel hmul

lemma lift_S_mul_G : lift S_ser * G = N_ser * (W_ser + V_ser) := by
  calc lift S_ser * G
      = D_ser * (W_ser + V_ser) * G := by rw [D_mul_WV]
    _ = (D_ser * G) * (W_ser + V_ser) := by ring
    _ = N_ser * (W_ser + V_ser) := by rw [D_mul_G]

/-! ### 5. Support bounds for W_ser and V_ser in T-degree -/

lemma coeff_lift_mul_coeff (q : ℚ⟦X⟧) (p : (ℚ[T;T⁻¹])⟦X⟧) (n : ℕ) (m : ℤ) :
    ((PowerSeries.coeff n (lift q * p)).coeff m) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k q * (PowerSeries.coeff (n - k) p).coeff m := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (lift q) * PowerSeries.coeff j p),
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [lift, PowerSeries.coeff_map, C_mul_coeff]

lemma coeff_CT_mul_coeff (d : ℤ) (p : (ℚ[T;T⁻¹])⟦X⟧) (n : ℕ) (m : ℤ) :
    ((PowerSeries.coeff n (PowerSeries.C (T d) * p)).coeff m) =
      (PowerSeries.coeff n p).coeff (m - d) := by
  rw [PowerSeries.coeff_C_mul, T_mul_coeff]

lemma lower_lift_mul (q : ℚ⟦X⟧) (p : (ℚ[T;T⁻¹])⟦X⟧) (a : ℤ)
    (hp : ∀ n : ℕ, ∀ m < a, (PowerSeries.coeff n p).coeff m = 0) :
    ∀ n : ℕ, ∀ m < a, (PowerSeries.coeff n (lift q * p)).coeff m = 0 := by
  intro n m hm
  rw [coeff_lift_mul_coeff]
  apply Finset.sum_eq_zero
  intro k _
  rw [hp (n - k) m hm, mul_zero]

lemma lower_CT_mul (d : ℤ) (p : (ℚ[T;T⁻¹])⟦X⟧) (a : ℤ)
    (hp : ∀ n : ℕ, ∀ m < a, (PowerSeries.coeff n p).coeff m = 0) :
    ∀ n : ℕ, ∀ m < a + d, (PowerSeries.coeff n (PowerSeries.C (T d) * p)).coeff m = 0 := by
  intro n m hm
  rw [coeff_CT_mul_coeff]
  exact hp n (m - d) (by omega)

lemma upper_lift_mul (q : ℚ⟦X⟧) (p : (ℚ[T;T⁻¹])⟦X⟧) (b : ℤ)
    (hp : ∀ n : ℕ, ∀ m > b, (PowerSeries.coeff n p).coeff m = 0) :
    ∀ n : ℕ, ∀ m > b, (PowerSeries.coeff n (lift q * p)).coeff m = 0 := by
  intro n m hm
  rw [coeff_lift_mul_coeff]
  apply Finset.sum_eq_zero
  intro k _
  rw [hp (n - k) m hm, mul_zero]

lemma upper_CT_mul (d : ℤ) (p : (ℚ[T;T⁻¹])⟦X⟧) (b : ℤ)
    (hp : ∀ n : ℕ, ∀ m > b, (PowerSeries.coeff n p).coeff m = 0) :
    ∀ n : ℕ, ∀ m > b + d, (PowerSeries.coeff n (PowerSeries.C (T d) * p)).coeff m = 0 := by
  intro n m hm
  rw [coeff_CT_mul_coeff]
  exact hp n (m - d) (by omega)

lemma W_lower : ∀ n : ℕ, ∀ m < 0, (PowerSeries.coeff n W_ser).coeff m = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m hm
    have hW : W_ser = 1 + lift u_ser * (PowerSeries.C (T 1) * W_ser) := by
      linear_combination W_spec
    rw [hW, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have h1 : ((PowerSeries.coeff n (1 : (ℚ[T;T⁻¹])⟦X⟧)).coeff m) = 0 := by
      rw [PowerSeries.coeff_one]
      split_ifs
      · change (LaurentPolynomial.C (1 : ℚ)).coeff m = 0
        rw [C_coeff]; simp [show m ≠ 0 by omega]
      · simp
    rw [h1, zero_add, coeff_lift_mul_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rcases k with _ | k
    · have hu0 : PowerSeries.coeff 0 u_ser = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, u_const]
      rw [hu0, zero_mul]
    · have hlt : n - (k + 1) < n := by omega
      rw [coeff_CT_mul_coeff, ih (n - (k + 1)) hlt (m - 1) (by omega), mul_zero]

lemma V_upper : ∀ n : ℕ, ∀ m > (-1 : ℤ), (PowerSeries.coeff n V_ser).coeff m = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m hm
    have hV : V_ser = lift ym_ser * (PowerSeries.C (T (-1)) * (1 + V_ser)) := by
      have hU : U_ser = 1 + V_ser := by
        unfold V_ser
        linear_combination U_spec
      calc V_ser
          = lift ym_ser * PowerSeries.C (T (-1)) * U_ser := rfl
        _ = lift ym_ser * PowerSeries.C (T (-1)) * (1 + V_ser) := by rw [hU]
        _ = lift ym_ser * (PowerSeries.C (T (-1)) * (1 + V_ser)) := by ring
    rw [hV, coeff_lift_mul_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rcases k with _ | k
    · have hym0 : PowerSeries.coeff 0 ym_ser = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, ym_const]
      rw [hym0, zero_mul]
    · have hlt : n - (k + 1) < n := by omega
      rw [coeff_CT_mul_coeff, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have h1 : ((PowerSeries.coeff (n - (k + 1)) (1 : (ℚ[T;T⁻¹])⟦X⟧)).coeff (m - (-1))) = 0 := by
        rw [PowerSeries.coeff_one]
        split_ifs
        · change (LaurentPolynomial.C (1 : ℚ)).coeff (m - (-1)) = 0
          rw [C_coeff]
          have hne : m - (-1) ≠ 0 := by omega
          rw [if_neg hne]
        · simp
      rw [h1, zero_add, ih (n - (k + 1)) hlt (m - (-1)) (by omega), mul_zero]

lemma lower_add (p q : (ℚ[T;T⁻¹])⟦X⟧) (a : ℤ)
    (hp : ∀ n : ℕ, ∀ m < a, (PowerSeries.coeff n p).coeff m = 0)
    (hq : ∀ n : ℕ, ∀ m < a, (PowerSeries.coeff n q).coeff m = 0) :
    ∀ n : ℕ, ∀ m < a, (PowerSeries.coeff n (p + q)).coeff m = 0 := by
  intro n m hm
  rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp n m hm, hq n m hm, add_zero]

lemma upper_add (p q : (ℚ[T;T⁻¹])⟦X⟧) (b : ℤ)
    (hp : ∀ n : ℕ, ∀ m > b, (PowerSeries.coeff n p).coeff m = 0)
    (hq : ∀ n : ℕ, ∀ m > b, (PowerSeries.coeff n q).coeff m = 0) :
    ∀ n : ℕ, ∀ m > b, (PowerSeries.coeff n (p + q)).coeff m = 0 := by
  intro n m hm
  rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp n m hm, hq n m hm, add_zero]

def A_ser : ℚ⟦X⟧ := PowerSeries.mk fun n => (a164141 n : ℚ)

lemma S_mul_A : S_ser * A_ser = N0_poly + Nm1_poly * u_ser + Np1_poly * ym_ser := by
  ext n
  have h1 := congrArg (fun p : (ℚ[T;T⁻¹])⟦X⟧ => (PowerSeries.coeff n p).coeff 0) lift_S_mul_G
  have hL : ((PowerSeries.coeff n (lift S_ser * G)).coeff 0) = PowerSeries.coeff n (S_ser * A_ser) := by
    rw [coeff_lift_mul_coeff, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i S_ser * PowerSeries.coeff j A_ser)]
    apply Finset.sum_congr rfl
    intro k _
    rw [coeff_G_zero]
    simp [A_ser]
  let W_tail := (lift u_ser * PowerSeries.C (T 1)) * (lift u_ser * PowerSeries.C (T 1)) * W_ser
  let V_tail := lift ym_ser * PowerSeries.C (T (-1)) * V_ser
  have hWV_decomp : W_ser + V_ser =
      (1 + lift u_ser * PowerSeries.C (T 1) + lift ym_ser * PowerSeries.C (T (-1))) +
      (W_tail + V_tail) := by
    have hW : W_ser = 1 + lift u_ser * PowerSeries.C (T 1) + W_tail := by
      dsimp [W_tail]
      linear_combination (1 + lift u_ser * PowerSeries.C (T 1)) * W_spec
    have hV : V_ser = lift ym_ser * PowerSeries.C (T (-1)) + V_tail := by
      have hU : U_ser = 1 + V_ser := by
        unfold V_ser
        linear_combination U_spec
      calc V_ser
          = lift ym_ser * PowerSeries.C (T (-1)) * U_ser := rfl
        _ = lift ym_ser * PowerSeries.C (T (-1)) * (1 + V_ser) := by rw [hU]
        _ = lift ym_ser * PowerSeries.C (T (-1)) + V_tail := by dsimp [V_tail]; ring
    linear_combination hW + hV
  have hW_tail_low : ∀ k : ℕ, ∀ m < 2, (PowerSeries.coeff k W_tail).coeff m = 0 := by
    have h0 : ∀ k : ℕ, ∀ m < 0, (PowerSeries.coeff k W_ser).coeff m = 0 := W_lower
    have h1' : ∀ k : ℕ, ∀ m < 1,
        (PowerSeries.coeff k (lift u_ser * (PowerSeries.C (T 1) * W_ser))).coeff m = 0 :=
      lower_lift_mul _ _ 1 (lower_CT_mul 1 _ 0 h0)
    have h2' : ∀ k : ℕ, ∀ m < 2,
        (PowerSeries.coeff k (lift u_ser * (PowerSeries.C (T 1) *
          (lift u_ser * (PowerSeries.C (T 1) * W_ser))))).coeff m = 0 :=
      lower_lift_mul _ _ 2 (lower_CT_mul 1 _ 1 h1')
    intro k m hm
    have heq : W_tail = lift u_ser * (PowerSeries.C (T 1) *
        (lift u_ser * (PowerSeries.C (T 1) * W_ser))) := by
      dsimp [W_tail]; ring
    rw [heq]
    exact h2' k m hm
  have hV_tail_up : ∀ k : ℕ, ∀ m > (-2 : ℤ), (PowerSeries.coeff k V_tail).coeff m = 0 := by
    have heq : V_tail = lift ym_ser * (PowerSeries.C (T (-1)) * V_ser) := by
      dsimp [V_tail]; ring
    rw [heq]
    exact upper_lift_mul _ _ (-2) (upper_CT_mul (-1) _ (-1) V_upper)
  have hNW : (PowerSeries.coeff n (N_ser * W_tail)).coeff 0 = 0 := by
    have hN_low : ∀ k : ℕ, ∀ m < (1 : ℤ),
        (PowerSeries.coeff k (N_ser * W_tail)).coeff m = 0 := by
      have heq : N_ser * W_tail =
          lift N0_poly * W_tail +
          PowerSeries.C (T (-1)) * (lift Nm1_poly * W_tail) +
          PowerSeries.C (T 1) * (lift Np1_poly * W_tail) := by
        unfold N_ser; ring
      rw [heq]
      apply lower_add
      · apply lower_add
        · intro k m hm; exact lower_lift_mul _ _ 2 hW_tail_low k m (by omega)
        · exact lower_CT_mul (-1) _ 2 (lower_lift_mul _ _ 2 hW_tail_low)
      · intro k m hm; exact lower_CT_mul 1 _ 2 (lower_lift_mul _ _ 2 hW_tail_low) k m (by omega)
    exact hN_low n 0 (by omega)
  have hNV : (PowerSeries.coeff n (N_ser * V_tail)).coeff 0 = 0 := by
    have hN_up : ∀ k : ℕ, ∀ m > (-1 : ℤ),
        (PowerSeries.coeff k (N_ser * V_tail)).coeff m = 0 := by
      have heq : N_ser * V_tail =
          lift N0_poly * V_tail +
          PowerSeries.C (T (-1)) * (lift Nm1_poly * V_tail) +
          PowerSeries.C (T 1) * (lift Np1_poly * V_tail) := by
        unfold N_ser; ring
      rw [heq]
      apply upper_add
      · apply upper_add
        · intro k m hm; exact upper_lift_mul _ _ (-2) hV_tail_up k m (by omega)
        · intro k m hm; exact upper_CT_mul (-1) _ (-2) (upper_lift_mul _ _ (-2) hV_tail_up) k m (by omega)
      · exact upper_CT_mul 1 _ (-2) (upper_lift_mul _ _ (-2) hV_tail_up)
    exact hN_up n 0 (by omega)
  have hN_main :
      (PowerSeries.coeff n (N_ser * (1 + lift u_ser * PowerSeries.C (T 1) +
        lift ym_ser * PowerSeries.C (T (-1))))).coeff 0 =
      PowerSeries.coeff n (N0_poly + Nm1_poly * u_ser + Np1_poly * ym_ser) := by
    have ht : PowerSeries.C (T (1 : ℤ) : ℚ[T;T⁻¹]) * PowerSeries.C (T (-1 : ℤ)) = 1 := by
      rw [CT_mul_CT, show (1 : ℤ) + -1 = 0 by omega, CT_zero]
    have hT2 : PowerSeries.C (T (1 : ℤ) : ℚ[T;T⁻¹]) * PowerSeries.C (T (1 : ℤ)) =
        PowerSeries.C (T (2 : ℤ)) := CT_mul_CT 1 1
    have hTm2 : PowerSeries.C (T (-1 : ℤ) : ℚ[T;T⁻¹]) * PowerSeries.C (T (-1 : ℤ)) =
        PowerSeries.C (T (-2 : ℤ)) := CT_mul_CT (-1) (-1)
    have hexp : N_ser * (1 + lift u_ser * PowerSeries.C (T 1) +
        lift ym_ser * PowerSeries.C (T (-1))) =
        lift (N0_poly + Nm1_poly * u_ser + Np1_poly * ym_ser) +
        PowerSeries.C (T 1) * lift (Np1_poly + N0_poly * u_ser) +
        PowerSeries.C (T (-1)) * lift (Nm1_poly + N0_poly * ym_ser) +
        PowerSeries.C (T 2) * lift (Np1_poly * u_ser) +
        PowerSeries.C (T (-2)) * lift (Nm1_poly * ym_ser) := by
      unfold N_ser
      simp only [map_add, map_mul]
      linear_combination (lift Nm1_poly * lift u_ser + lift Np1_poly * lift ym_ser) * ht +
        lift Np1_poly * lift u_ser * hT2 + lift Nm1_poly * lift ym_ser * hTm2
    have hcoeff0 : ∀ q : ℚ⟦X⟧, (PowerSeries.coeff n (lift q)).coeff 0 = PowerSeries.coeff n q := by
      intro q
      rw [lift, PowerSeries.coeff_map, C_coeff]
      simp
    have hcoeff_ne : ∀ (d : ℤ), d ≠ 0 → ∀ q : ℚ⟦X⟧,
        (PowerSeries.coeff n (PowerSeries.C (T d) * lift q)).coeff 0 = 0 := by
      intro d hd q
      rw [PowerSeries.coeff_C_mul, T_mul_coeff, lift, PowerSeries.coeff_map, C_coeff]
      have hne : (0 : ℤ) - d ≠ 0 := by omega
      rw [if_neg hne]
    rw [hexp]
    simp only [(PowerSeries.coeff n).map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      hcoeff0, hcoeff_ne 1 (by omega), hcoeff_ne (-1) (by omega),
      hcoeff_ne 2 (by omega), hcoeff_ne (-2) (by omega), add_zero]
  have hRHS : (PowerSeries.coeff n (N_ser * (W_ser + V_ser))).coeff 0 =
      PowerSeries.coeff n (N0_poly + Nm1_poly * u_ser + Np1_poly * ym_ser) := by
    have htail : (PowerSeries.coeff n (N_ser * (W_tail + V_tail))).coeff 0 = 0 := by
      rw [mul_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hNW, hNV, add_zero]
    rw [hWV_decomp, mul_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      hN_main, htail, add_zero]
  rw [← hL, h1, hRHS]

/-! ### 6. Algebraic equation H * S4 = P, ODE, and Mathar recurrence -/

def H_ser : ℚ⟦X⟧ := 2 * X * (1 - X) * A_ser + (1 - 2 * X)
def P_poly : ℚ⟦X⟧ := 1 - X + 2 * X ^ 2
def L_poly : ℚ⟦X⟧ := 1 - 3 * X + 5 * X ^ 2 - 9 * X ^ 3 + 10 * X ^ 4 - 12 * X ^ 5 + 8 * X ^ 6
def R_ode_poly : ℚ⟦X⟧ := 4 * X - 8 * X ^ 3

lemma H_mul_S4 : H_ser * S4_ser = P_poly := by
  have hS_A_BS : S_ser * A_ser * BS_ser =
      N0_poly * BS_ser + 2 * (Nm1_poly * Q_poly + Np1_poly * R_poly) := by
    calc S_ser * A_ser * BS_ser
        = (N0_poly + Nm1_poly * u_ser + Np1_poly * ym_ser) * BS_ser := by rw [S_mul_A]
      _ = N0_poly * BS_ser + 2 * Nm1_poly * Q_poly * (BS_ser * BS_inv) +
            2 * Np1_poly * R_poly * (BS_ser * BS_inv) := by
          unfold u_ser ym_ser; ring
      _ = N0_poly * BS_ser + 2 * (Nm1_poly * Q_poly + Np1_poly * R_poly) := by
          rw [BS_mul_inv]; ring
  have hprod : (H_ser * S4_ser - P_poly) * BS_ser = 0 := by
    have hBS_def : BS_ser = B_poly + (1 - X) * S4_ser := rfl
    have hS_def : S_ser = (1 - X) * S4_ser := rfl
    have h1 : 2 * X * (1 - X) * N0_poly + (1 - 2 * X) * B_poly - P_poly * (1 - X) = 0 := by
      unfold N0_poly B_poly P_poly; ring
    have h2 : 2 * X * N0_poly * B_poly + 4 * X * (Nm1_poly * Q_poly + Np1_poly * R_poly) -
        P_poly * B_poly + (1 - 2 * X) * (1 - X) * D4_poly = 0 := by
      unfold N0_poly B_poly Nm1_poly Q_poly Np1_poly R_poly P_poly D4_poly; ring
    unfold H_ser
    calc ((2 * X * (1 - X) * A_ser + (1 - 2 * X)) * S4_ser - P_poly) * BS_ser
        = 2 * X * (S_ser * A_ser * BS_ser) + ((1 - 2 * X) * S4_ser - P_poly) *
            (B_poly + (1 - X) * S4_ser) := by rw [hS_def, ← hBS_def]; ring
      _ = 2 * X * (N0_poly * (B_poly + (1 - X) * S4_ser) +
            2 * (Nm1_poly * Q_poly + Np1_poly * R_poly)) +
            ((1 - 2 * X) * S4_ser - P_poly) * (B_poly + (1 - X) * S4_ser) := by
          rw [hS_A_BS, hBS_def]
      _ = (2 * X * N0_poly * B_poly + 4 * X * (Nm1_poly * Q_poly + Np1_poly * R_poly) -
            P_poly * B_poly + (1 - 2 * X) * (1 - X) * (S4_ser * S4_ser)) +
            (2 * X * (1 - X) * N0_poly + (1 - 2 * X) * B_poly - P_poly * (1 - X)) * S4_ser := by
          ring
      _ = 0 := by rw [S4_sq, h1, h2]; ring
  have hmul : BS_ser * (H_ser * S4_ser - P_poly) = BS_ser * 0 := by
    rw [mul_zero]; linear_combination hprod
  exact sub_eq_zero.mp (BS_isUnit.mul_left_cancel hmul)

lemma deriv_ofNat (k : ℕ) : PowerSeries.derivative ℚ (k : ℚ⟦X⟧) = 0 := by
  rw [← map_natCast PowerSeries.C k, PowerSeries.derivative_C]

lemma H_ode : L_poly * PowerSeries.derivative ℚ H_ser = R_ode_poly * H_ser := by
  have hsq : H_ser * H_ser * D4_poly = P_poly * P_poly := by
    calc H_ser * H_ser * D4_poly
        = (H_ser * S4_ser) * (H_ser * S4_ser) := by rw [← S4_sq]; ring
      _ = P_poly * P_poly := by rw [H_mul_S4]
  have hd := congrArg (PowerSeries.derivative ℚ) hsq
  simp only [Derivation.leibniz, smul_eq_mul] at hd
  have hd_mul := congrArg (fun x => P_poly * x) hd
  have hX2 : PowerSeries.derivative ℚ (X ^ 2 : ℚ⟦X⟧) = 2 * X := by
    rw [sq, Derivation.leibniz, PowerSeries.derivative_X]
    simp only [smul_eq_mul, mul_one]; ring
  have hX3 : PowerSeries.derivative ℚ (X ^ 3 : ℚ⟦X⟧) = 3 * X ^ 2 := by
    rw [show (X : ℚ⟦X⟧) ^ 3 = X * X ^ 2 by ring, Derivation.leibniz,
      PowerSeries.derivative_X, hX2]
    simp only [smul_eq_mul, mul_one]; ring
  have h2_deriv : PowerSeries.derivative ℚ (2 : ℚ⟦X⟧) = 0 := by simpa using deriv_ofNat 2
  have h4_deriv : PowerSeries.derivative ℚ (4 : ℚ⟦X⟧) = 0 := by simpa using deriv_ofNat 4
  have hP_deriv : PowerSeries.derivative ℚ P_poly = -1 + 4 * X := by
    unfold P_poly
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul,
      PowerSeries.derivative_X, Derivation.map_one_eq_zero, h2_deriv, hX2]
    ring
  have hD4_deriv : PowerSeries.derivative ℚ D4_poly = -2 + 2 * X - 12 * X ^ 2 + 16 * X ^ 3 := by
    unfold D4_poly
    simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul,
      PowerSeries.derivative_X, Derivation.map_one_eq_zero, h2_deriv, hX2, hX3]
    ring
  have hL_eq : L_poly = P_poly * D4_poly := by
    unfold L_poly P_poly D4_poly; ring
  have hR_eq : 2 * R_ode_poly = 2 * PowerSeries.derivative ℚ P_poly * D4_poly -
      P_poly * PowerSeries.derivative ℚ D4_poly := by
    rw [hP_deriv, hD4_deriv]
    unfold R_ode_poly P_poly D4_poly; ring
  have hH_unit : IsUnit H_ser := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [H_ser]
  have hHH_unit : IsUnit (H_ser * H_ser) := hH_unit.mul hH_unit
  have hHH_eq : H_ser * H_ser * (2 * L_poly * PowerSeries.derivative ℚ H_ser) =
      H_ser * H_ser * (2 * R_ode_poly * H_ser) := by
    rw [hL_eq, hR_eq]
    linear_combination H_ser * hd_mul - 2 * H_ser * PowerSeries.derivative ℚ P_poly * hsq
  have h2 := hHH_unit.mul_left_cancel hHH_eq
  calc L_poly * PowerSeries.derivative ℚ H_ser
      = half_q * (2 * L_poly * PowerSeries.derivative ℚ H_ser) := by
          calc L_poly * PowerSeries.derivative ℚ H_ser
              = (2 * half_q) * (L_poly * PowerSeries.derivative ℚ H_ser) := by
                  rw [two_mul_half_q, one_mul]
            _ = half_q * (2 * L_poly * PowerSeries.derivative ℚ H_ser) := by ring
    _ = half_q * (2 * R_ode_poly * H_ser) := by rw [h2]
    _ = (2 * half_q) * (R_ode_poly * H_ser) := by ring
    _ = R_ode_poly * H_ser := by rw [two_mul_half_q, one_mul]

lemma coeff_X_pow_mul_ite (k n : ℕ) (p : ℚ⟦X⟧) :
    PowerSeries.coeff n (X ^ k * p) = if k ≤ n then PowerSeries.coeff (n - k) p else 0 := by
  split_ifs with hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel]
    exact PowerSeries.coeff_X_pow_mul p k d
  · rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i (X ^ k) * PowerSeries.coeff j p)]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [PowerSeries.coeff_X_pow]
    have hne : i ≠ k := by omega
    simp [hne]

lemma coeff_H_ge2 (m : ℕ) (hm : 2 ≤ m) :
    PowerSeries.coeff m H_ser = 2 * ((a164141 (m - 1) : ℚ) - (a164141 (m - 2) : ℚ)) := by
  have heq : H_ser = PowerSeries.C 2 * (X * A_ser) - PowerSeries.C 2 * (X ^ 2 * A_ser) +
      (1 - PowerSeries.C 2 * X) := by
    unfold H_ser
    simp only [map_ofNat]
    ring
  rw [heq]
  have h1 : PowerSeries.coeff m (1 - PowerSeries.C 2 * X : ℚ⟦X⟧) = 0 := by
    have hm0 : m ≠ 0 := by omega
    have hm1 : m ≠ 1 := by omega
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_C_mul, hm0, hm1]
  have hX1 : PowerSeries.coeff m (X * A_ser) = (a164141 (m - 1) : ℚ) := by
    have := coeff_X_pow_mul_ite 1 m A_ser
    rw [pow_one] at this
    rw [this, if_pos (by omega)]
    simp [A_ser]
  have hX2 : PowerSeries.coeff m (X ^ 2 * A_ser) = (a164141 (m - 2) : ℚ) := by
    rw [coeff_X_pow_mul_ite 2 m A_ser, if_pos (by omega)]
    simp [A_ser]
  rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hX1, hX2, h1]
  ring

lemma final :
    ∀ n : ℕ, 7 ≤ n →
      ((n : ℤ) + 1) * a164141Z n
        + (-(4 * (n : ℤ)) - 1) * a164141Z (n - 1)
        + (8 * (n : ℤ) - 9) * a164141Z (n - 2)
        + (-(14 * (n : ℤ)) + 27) * a164141Z (n - 3)
        + (19 * (n : ℤ) - 40) * a164141Z (n - 4)
        + 2 * (-(11 * (n : ℤ)) + 35) * a164141Z (n - 5)
        + 4 * (5 * (n : ℤ) - 22) * a164141Z (n - 6)
        + 8 * (-(n : ℤ) + 5) * a164141Z (n - 7) = 0 := by
  intro n hn
  have hode := congrArg (PowerSeries.coeff n) H_ode
  have hL_exp : L_poly * PowerSeries.derivative ℚ H_ser =
      PowerSeries.derivative ℚ H_ser -
      PowerSeries.C 3 * (X * PowerSeries.derivative ℚ H_ser) +
      PowerSeries.C 5 * (X ^ 2 * PowerSeries.derivative ℚ H_ser) -
      PowerSeries.C 9 * (X ^ 3 * PowerSeries.derivative ℚ H_ser) +
      PowerSeries.C 10 * (X ^ 4 * PowerSeries.derivative ℚ H_ser) -
      PowerSeries.C 12 * (X ^ 5 * PowerSeries.derivative ℚ H_ser) +
      PowerSeries.C 8 * (X ^ 6 * PowerSeries.derivative ℚ H_ser) := by
    unfold L_poly
    simp only [map_ofNat]
    ring
  have hR_exp : R_ode_poly * H_ser =
      PowerSeries.C 4 * (X * H_ser) - PowerSeries.C 8 * (X ^ 3 * H_ser) := by
    unfold R_ode_poly
    simp only [map_ofNat]
    ring
  rw [hL_exp, hR_exp] at hode
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul] at hode
  have hc0 : PowerSeries.coeff n (PowerSeries.derivative ℚ H_ser) =
      2 * ((a164141 n : ℚ) - (a164141 (n - 1) : ℚ)) * ((n : ℚ) + 1) := by
    rw [PowerSeries.coeff_derivative, coeff_H_ge2 _ (by omega)]
    simp [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega]
  have hck (k : ℕ) (hk : k ≤ 6) :
      PowerSeries.coeff n (X ^ k * PowerSeries.derivative ℚ H_ser) =
        2 * ((a164141 (n - k) : ℚ) - (a164141 (n - (k + 1)) : ℚ)) * ((n : ℚ) - k + 1) := by
    rw [coeff_X_pow_mul_ite k n, if_pos (by omega), PowerSeries.coeff_derivative,
      coeff_H_ge2 _ (by omega)]
    have hs1 : n - k + 1 - 1 = n - k := by omega
    have hs2 : n - k + 1 - 2 = n - (k + 1) := by omega
    have hcast : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hs1, hs2, hcast]
  have hcX1 : PowerSeries.coeff n (X * H_ser) =
      2 * ((a164141 (n - 2) : ℚ) - (a164141 (n - 3) : ℚ)) := by
    have := coeff_X_pow_mul_ite 1 n H_ser
    rw [pow_one] at this
    rw [this, if_pos (by omega), coeff_H_ge2 _ (by omega)]
    simp [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega]
  have hcX3 : PowerSeries.coeff n (X ^ 3 * H_ser) =
      2 * ((a164141 (n - 4) : ℚ) - (a164141 (n - 5) : ℚ)) := by
    rw [coeff_X_pow_mul_ite 3 n, if_pos (by omega), coeff_H_ge2 _ (by omega)]
    simp [show n - 3 - 1 = n - 4 by omega, show n - 3 - 2 = n - 5 by omega]
  have hck1 := hck 1 (by omega)
  rw [pow_one] at hck1
  rw [hc0, hck1, hck 2 (by omega), hck 3 (by omega), hck 4 (by omega),
    hck 5 (by omega), hck 6 (by omega), hcX1, hcX3] at hode
  push_cast at hode
  have hQ : ((n : ℚ) + 1) * (a164141 n : ℚ)
      + (-(4 * (n : ℚ)) - 1) * (a164141 (n - 1) : ℚ)
      + (8 * (n : ℚ) - 9) * (a164141 (n - 2) : ℚ)
      + (-(14 * (n : ℚ)) + 27) * (a164141 (n - 3) : ℚ)
      + (19 * (n : ℚ) - 40) * (a164141 (n - 4) : ℚ)
      + 2 * (-(11 * (n : ℚ)) + 35) * (a164141 (n - 5) : ℚ)
      + 4 * (5 * (n : ℚ) - 22) * (a164141 (n - 6) : ℚ)
      + 8 * (-(n : ℚ) + 5) * (a164141 (n - 7) : ℚ) = 0 := by
    linear_combination (1 / 2 : ℚ) * hode
  change ((n : ℤ) + 1) * (a164141 n : ℤ)
      + (-(4 * (n : ℤ)) - 1) * (a164141 (n - 1) : ℤ)
      + (8 * (n : ℤ) - 9) * (a164141 (n - 2) : ℤ)
      + (-(14 * (n : ℤ)) + 27) * (a164141 (n - 3) : ℤ)
      + (19 * (n : ℤ) - 40) * (a164141 (n - 4) : ℤ)
      + 2 * (-(11 * (n : ℤ)) + 35) * (a164141 (n - 5) : ℤ)
      + 4 * (5 * (n : ℤ) - 22) * (a164141 (n - 6) : ℤ)
      + 8 * (-(n : ℤ) + 5) * (a164141 (n - 7) : ℤ) = 0
  exact_mod_cast hQ

end

end A164141

theorem OMA.solution : type_of% @OMA.S_oeis_a164141.main := A164141.final
