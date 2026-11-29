import OMAStatements.S_oeis_a386656

/-!
# A386656: a(n) mod 6 is [4, 3, 2, 1, 0, 1] repeating for n >= 6

Proof outline.
* Abel's binomial identity (proved by induction via derivatives and a finite-difference
  evaluation) gives the convolution `ab n (x + y) = sum C(n,k) ab k x * ab (n-k) y` for
  `ab k x = x (x + k)^(k-1)`, so `F r = sum (-1)^n ab n r x^n / n!` satisfies
  `F (x + y) = F x * F y`, and `W = X * F 1`, `W^m = X^m * F m`.
* Hence `a N = sum_n C(N,n) (-1)^(N-n) sum_m C(n,m) 3^(n(n-m)) A (N-n) m`, an integer `z N`.
* Mod 3 only `m = n` survives and the sum collapses to `(1 - N)^(N-1)`; mod 2 only `n = 1`
  survives and gives `N`. Combine by cases on `N mod 6`.
-/

open Finset Polynomial
open fwdDiff

namespace A386

open OMA.S_oeis_a386656

theorem fd (N : ℕ) (hN : 0 < N) (x : ℚ) :
    ∑ k ∈ range (N + 1), (-1 : ℚ) ^ (N - k) * (N.choose k : ℚ) * (x + k) ^ (N - 1) = 0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℚ) (j := N - 1) (n := N) (by omega)) x
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa [zsmul_eq_mul] using h

def ab (k : ℕ) (x : ℚ) : ℚ := if k = 0 then 1 else x * (x + k) ^ (k - 1)

/-- The Abel polynomial in `Y`. -/
noncomputable def P (n : ℕ) (x : ℚ) : ℚ[X] :=
  (X + C (x + n)) ^ n -
    ∑ k ∈ range (n + 1), C ((n.choose k : ℚ) * ab k x) * (X + C ((n - k : ℕ) : ℚ)) ^ (n - k)

theorem P_eval (n : ℕ) (x Y : ℚ) : (P n x).eval Y =
    (Y + (x + n)) ^ n -
      ∑ k ∈ range (n + 1), (n.choose k : ℚ) * ab k x * (Y + ((n - k : ℕ) : ℚ)) ^ (n - k) := by
  simp [P, eval_finsetSum]

theorem P_deriv (n : ℕ) (x : ℚ) : derivative (P (n + 1) x) =
    C ((n + 1 : ℕ) : ℚ) * (X + C (x + (n + 1 : ℕ))) ^ n -
      ∑ k ∈ range (n + 2), C (((n + 1).choose k : ℚ) * ab k x) *
        (C ((n + 1 - k : ℕ) : ℚ) * (X + C ((n + 1 - k : ℕ) : ℚ)) ^ (n + 1 - k - 1)) := by
  unfold P
  rw [derivative_sub, derivative_sum]
  congr 1
  · rw [derivative_pow]; simp
  · apply sum_congr rfl
    intro k _
    rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow]
    simp

theorem P_deriv_eval (n : ℕ) (x Y : ℚ) :
    (derivative (P (n + 1) x)).eval Y = (n + 1) * (P n x).eval (Y + 1) := by
  rw [P_deriv, P_eval]
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_finsetSum]
  rw [sum_range_succ, mul_sub, mul_sum]
  have last : (((n + 1).choose (n + 1) : ℚ) * ab (n + 1) x) *
      ((((n + 1 - (n + 1) : ℕ) : ℚ)) * (Y + ((n + 1 - (n + 1) : ℕ) : ℚ)) ^ (n + 1 - (n + 1) - 1)) = 0 := by
    simp
  rw [last, add_zero]
  congr 1
  · push_cast; ring
  · apply sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have e1 : n + 1 - k = (n - k) + 1 := by omega
    have e2 : ((n + 1).choose k : ℚ) * (((n - k) + 1 : ℕ) : ℚ) = ((n : ℚ) + 1) * (n.choose k : ℚ) := by
      have := Nat.choose_mul_succ_eq n k
      have h2 : ((n.choose k * (n + 1) : ℕ) : ℚ) = (((n + 1).choose k * (n + 1 - k) : ℕ) : ℚ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℚ) this
      rw [e1] at h2
      push_cast at h2 ⊢
      linarith
    rw [e1, Nat.add_sub_cancel]
    push_cast at e2 ⊢
    linear_combination (ab k x * (Y + ((n - k : ℕ) : ℚ) + 1) ^ (n - k)) * e2

theorem P_zero : ∀ (n : ℕ) (x : ℚ), P n x = 0 := by
  intro n
  induction n with
  | zero => intro x; simp [P, ab]
  | succ n ih =>
    intro x
    have hd : derivative (P (n + 1) x) = 0 := by
      apply Polynomial.funext
      intro Y
      rw [P_deriv_eval, ih x]; simp
    have hc := eq_C_of_derivative_eq_zero hd
    have h0 : (P (n + 1) x).eval (-(x + (n + 1 : ℕ))) = 0 := by
      rw [P_eval]
      have hf := fd (n + 1) (Nat.succ_pos n) x
      have key : ∀ k ∈ range (n + 1 + 1), ((n + 1).choose k : ℚ) * ab k x *
          (-(x + (n + 1 : ℕ)) + ((n + 1 - k : ℕ) : ℚ)) ^ (n + 1 - k) =
          x * ((-1 : ℚ) ^ (n + 1 - k) * ((n + 1).choose k : ℚ) * (x + k) ^ (n + 1 - 1)) := by
        intro k hk
        have hk' : k ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have e : (-(x + ((n + 1 : ℕ) : ℚ)) + ((n + 1 - k : ℕ) : ℚ)) = -(x + k) := by
          push_cast [Nat.cast_sub hk']; ring
        rw [e, neg_pow]
        by_cases h : k = 0
        · subst h
          simp only [ab, if_true, Nat.sub_zero, Nat.cast_zero, add_zero, Nat.choose_zero_right,
            Nat.cast_one, one_mul, Nat.add_sub_cancel]
          rw [pow_succ]; ring
        · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h
          simp only [ab, if_neg h, Nat.add_sub_cancel]
          have e3 : (x + (k : ℚ)) ^ n = (x + k) ^ (k - 1) * (x + k) ^ (n + 1 - k) := by
            rw [← pow_add]; congr 1; omega
          rw [e3]; ring
      rw [sum_congr rfl key, ← mul_sum, hf]
      simp
    rw [hc] at h0 ⊢
    simp only [eval_C] at h0
    rw [h0]; simp

/-- Abel's binomial identity. -/
theorem abel (n : ℕ) (x Y : ℚ) : (Y + (x + n)) ^ n =
    ∑ k ∈ range (n + 1), (n.choose k : ℚ) * ab k x * (Y + ((n - k : ℕ) : ℚ)) ^ (n - k) := by
  have h := P_eval n x Y
  rw [P_zero] at h
  simp only [eval_zero] at h
  linarith


theorem conv (n : ℕ) (x y : ℚ) :
    ab n (x + y) = ∑ k ∈ range (n + 1), (n.choose k : ℚ) * ab k x * ab (n - k) y := by
  cases n with
  | zero => simp [ab]
  | succ n =>
    have H1 := abel (n + 1) x y
    have H2 := abel n x (y + 1)
    have hterm : ∀ k ∈ range (n + 1), ((n + 1).choose k : ℚ) * ab k x * ab (n + 1 - k) y =
        ((n + 1).choose k : ℚ) * ab k x * (y + ((n + 1 - k : ℕ) : ℚ)) ^ (n + 1 - k) -
          ((n : ℚ) + 1) * ((n.choose k : ℚ) * ab k x * (y + 1 + ((n - k : ℕ) : ℚ)) ^ (n - k)) := by
      intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have e1 : n + 1 - k = (n - k) + 1 := by omega
      have e2 : ((n + 1).choose k : ℚ) * (((n - k : ℕ) : ℚ) + 1) = ((n : ℚ) + 1) * (n.choose k : ℚ) := by
        have := Nat.choose_mul_succ_eq n k
        have h2 : ((n.choose k * (n + 1) : ℕ) : ℚ) = (((n + 1).choose k * (n + 1 - k) : ℕ) : ℚ) := by
          exact_mod_cast congrArg (Nat.cast : ℕ → ℚ) this
        rw [e1] at h2
        push_cast at h2
        linarith
      have ha : ab (n - k + 1) y = y * (y + ((n - k + 1 : ℕ) : ℚ)) ^ (n - k) := by simp [ab]
      rw [e1, ha]
      push_cast
      linear_combination (- ab k x * (y + (((n - k : ℕ) : ℚ) + 1)) ^ (n - k)) * e2
    rw [sum_range_succ, sum_congr rfl hterm, sum_sub_distrib, ← mul_sum, ← H2]
    rw [sum_range_succ] at H1
    have hS := eq_sub_of_add_eq H1.symm
    rw [hS]
    have a1 : ab (n + 1) (x + y) = (x + y) * (x + y + ((n + 1 : ℕ) : ℚ)) ^ n := by simp [ab]
    have a2 : ab (n + 1) x = x * (x + ((n + 1 : ℕ) : ℚ)) ^ n := by simp [ab]
    have a3 : ab (n + 1 - (n + 1)) y = 1 := by simp [ab]
    rw [a1, a2, a3, Nat.sub_self, pow_zero, Nat.choose_self]
    push_cast
    ring

noncomputable def F (r : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-1) ^ n * ab n r / (n.factorial : ℚ)

theorem F_add (x y : ℚ) : F (x + y) = F x * F y := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (F x) * PowerSeries.coeff j (F y))]
  simp only [F, PowerSeries.coeff_mk]
  rw [conv, mul_sum, sum_div]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Nat.cast_choose ℚ hk']
  have e : (-1 : ℚ) ^ n = (-1) ^ k * (-1) ^ (n - k) := by rw [← pow_add]; congr 1; omega
  rw [e]
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem F_zero : F 0 = 1 := by
  ext n
  rcases n with _ | n <;> simp [F, ab, PowerSeries.coeff_one]

theorem F_nat (m : ℕ) : F (m : ℚ) = (F 1) ^ m := by
  induction m with
  | zero => rw [Nat.cast_zero, F_zero, pow_zero]
  | succ m ih => rw [Nat.cast_succ, F_add, ih, pow_succ]

theorem W_eq : W = PowerSeries.X * F 1 := by
  ext n
  rcases n with _ | n
  · simp [W]
  · rw [PowerSeries.coeff_succ_X_mul]
    rcases n with _ | n
    · simp [W, F, ab]
    · have hW : PowerSeries.coeff (n + 1 + 1) W =
          (-1) ^ (n + 1) * ((n + 1 + 1 : ℕ) : ℚ) ^ (n + 1) / ((n + 1 + 1).factorial : ℚ) := by
        simp [W]
      have hF : PowerSeries.coeff (n + 1) (F 1) =
          (-1) ^ (n + 1) * (1 + ((n + 1 : ℕ) : ℚ)) ^ n / ((n + 1).factorial : ℚ) := by
        simp [F, ab]
      rw [hW, hF, Nat.factorial_succ (n + 1)]
      have h3 : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
      have h4 : ((n : ℚ) + 1 + 1) ≠ 0 := by positivity
      push_cast
      field_simp; ring

theorem coeff_G (n d : ℕ) (c : ℚ) : PowerSeries.coeff d ((PowerSeries.C c + F 1) ^ n) =
    ∑ m ∈ range (n + 1), (-1) ^ d * ab d m / (d.factorial : ℚ) * c ^ (n - m) * (n.choose m : ℚ) := by
  rw [add_comm, add_pow, map_sum]
  apply sum_congr rfl
  intro m _
  rw [← F_nat, ← map_pow, ← map_natCast (PowerSeries.C (R := ℚ)) (n.choose m),
    PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_C]
  simp [F]

theorem a_eq (N : ℕ) : a N = ∑ n ∈ range (N + 1), (N.choose n : ℚ) * (-1) ^ (N - n) *
    ∑ m ∈ range (n + 1), (n.choose m : ℚ) * 3 ^ (n * (n - m)) * ab (N - n) m := by
  unfold a
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  have hn' : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hn)
  have ht : PowerSeries.coeff N (term n) = (n.factorial : ℚ)⁻¹ *
      ∑ m ∈ range (n + 1), (-1) ^ (N - n) * ab (N - n) m / ((N - n).factorial : ℚ) *
        ((3 : ℚ) ^ n) ^ (n - m) * (n.choose m : ℚ) := by
    unfold term
    rw [W_eq, show PowerSeries.C ((3 : ℚ) ^ n) * PowerSeries.X + PowerSeries.X * F 1 =
      PowerSeries.X * (PowerSeries.C ((3 : ℚ) ^ n) + F 1) by ring, mul_pow,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos hn', coeff_G]
  rw [ht, Nat.cast_choose ℚ hn']
  simp only [mul_sum]
  apply sum_congr rfl
  intro m _
  rw [← pow_mul]
  have h1 : (n.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((N - n).factorial : ℚ) ≠ 0 := by positivity
  have h3 : (N.factorial : ℚ) ≠ 0 := by positivity
  field_simp

/-! ## Integer side -/

def A (d : ℕ) (j : ℤ) : ℤ := if d = 0 then 1 else j * (j + d) ^ (d - 1)

def inner (N n : ℕ) : ℤ :=
  ∑ j ∈ range (n + 1), (n.choose j : ℤ) * 3 ^ (n * (n - j)) * A (N - n) j

def z (N : ℕ) : ℤ := ∑ n ∈ range (N + 1), (N.choose n : ℤ) * (-1) ^ (N - n) * inner N n

theorem ab_cast (d m : ℕ) : ab d (m : ℚ) = ((A d (m : ℤ) : ℤ) : ℚ) := by
  unfold ab A
  split_ifs <;> simp

theorem a_cast (N : ℕ) : a N = ((z N : ℤ) : ℚ) := by
  rw [a_eq]
  unfold z inner
  push_cast
  simp only [ab_cast]

theorem modEq_sum {m : ℤ} {s : Finset ℕ} {f g : ℕ → ℤ} (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h _ (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem A_mod2 (d : ℕ) (hd : d ≠ 0) (j : ℤ) : A d j ≡ j * (1 + (d : ℤ)) ^ (d - 1) [ZMOD 2] := by
  simp only [A, if_neg hd]
  rcases Int.emod_two_eq_zero_or_one j with h | h
  · have hj : j ≡ 0 [ZMOD 2] := by unfold Int.ModEq; omega
    have e1 := hj.mul_right ((j + (d : ℤ)) ^ (d - 1))
    have e2 := hj.mul_right ((1 + (d : ℤ)) ^ (d - 1))
    simp only [zero_mul] at e1 e2
    exact e1.trans e2.symm
  · have hj : j ≡ 1 [ZMOD 2] := by unfold Int.ModEq; omega
    exact Int.ModEq.mul_left j ((hj.add_right _).pow _)

theorem sum_choose_mul (n : ℕ) :
    ∑ j ∈ range (n + 1), (n.choose j : ℤ) * (j : ℤ) = n * 2 ^ (n - 1) := by
  have h : ∑ j ∈ range (n + 1), n.choose j * j = n * 2 ^ (n - 1) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right, mul_zero, add_zero, Nat.add_sub_cancel]
      rw [← Nat.sum_range_choose n, mul_sum]
      apply sum_congr rfl
      intro j _
      exact (Nat.add_one_mul_choose_eq n j).symm
  exact_mod_cast h

theorem inner_mod2 (N n : ℕ) (hn : n < N) :
    inner N n ≡ (1 + ((N - n : ℕ) : ℤ)) ^ (N - n - 1) * (n * 2 ^ (n - 1)) [ZMOD 2] := by
  have hd : N - n ≠ 0 := by omega
  rw [← sum_choose_mul, mul_sum]
  unfold inner
  apply modEq_sum
  intro j _
  have h3 : (3 : ℤ) ^ (n * (n - j)) ≡ 1 [ZMOD 2] := by
    have h : (3 : ℤ) ≡ 1 [ZMOD 2] := by decide
    have h' := h.pow (n * (n - j))
    rwa [one_pow] at h'
  have h := ((Int.ModEq.refl (n.choose j : ℤ)).mul h3).mul (A_mod2 (N - n) hd j)
  have e : (n.choose j : ℤ) * 1 * ((j : ℤ) * (1 + ((N - n : ℕ) : ℤ)) ^ (N - n - 1)) =
      (1 + ((N - n : ℕ) : ℤ)) ^ (N - n - 1) * ((n.choose j : ℤ) * j) := by ring
  rw [e] at h
  exact h

theorem z_mod2 (N : ℕ) (hN : 3 ≤ N) : z N ≡ (N : ℤ) [ZMOD 2] := by
  have key : ∀ n ∈ range (N + 1), (N.choose n : ℤ) * (-1) ^ (N - n) * inner N n ≡
      (if n = 1 then (N : ℤ) else 0) [ZMOD 2] := by
    intro n hn
    have hn' : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hn)
    by_cases h1 : n = 1
    · subst h1
      rw [if_pos rfl]
      have hi := inner_mod2 N 1 (by omega)
      have e : (1 + ((N - 1 : ℕ) : ℤ)) = N := by
        rw [Nat.cast_sub (show 1 ≤ N by omega)]; push_cast; ring
      have e2 : ((1 : ℕ) : ℤ) * 2 ^ (1 - 1) = 1 := by norm_num
      rw [e, e2, mul_one] at hi
      have ht := (Int.ModEq.refl ((N.choose 1 : ℤ) * (-1) ^ (N - 1))).mul hi
      refine ht.trans ?_
      rw [Nat.choose_one_right]
      rcases Int.emod_two_eq_zero_or_one (N : ℤ) with h | h
      · have hN0 : (N : ℤ) ≡ 0 [ZMOD 2] := by unfold Int.ModEq; omega
        have a1 := (hN0.mul_right ((-1 : ℤ) ^ (N - 1))).mul_right ((N : ℤ) ^ (N - 1 - 1))
        simp only [zero_mul] at a1
        exact a1.trans hN0.symm
      · have hN1 : (N : ℤ) ≡ 1 [ZMOD 2] := by unfold Int.ModEq; omega
        have hm : (-1 : ℤ) ≡ 1 [ZMOD 2] := by decide
        have a1 := (hN1.mul (hm.pow (N - 1))).mul (hN1.pow (N - 1 - 1))
        simp only [one_pow, mul_one] at a1
        exact a1.trans hN1.symm
    · rw [if_neg h1]
      apply Int.modEq_zero_iff_dvd.mpr
      apply Dvd.dvd.mul_left
      by_cases hN' : n = N
      · rw [hN']
        have hs : inner N N ≡ ∑ j ∈ range (N + 1), (N.choose j : ℤ) [ZMOD 2] := by
          unfold inner
          apply modEq_sum
          intro j _
          have h3 : (3 : ℤ) ^ (N * (N - j)) ≡ 1 [ZMOD 2] := by
            have h : (3 : ℤ) ≡ 1 [ZMOD 2] := by decide
            have h' := h.pow (N * (N - j))
            rwa [one_pow] at h'
          have h := (Int.ModEq.refl (N.choose j : ℤ)).mul h3
          have hA : A (N - N) (j : ℤ) = 1 := by simp [A]
          rw [hA, mul_one]
          rw [mul_one] at h
          exact h
        have e : ∑ j ∈ range (N + 1), (N.choose j : ℤ) = 2 ^ N := by
          exact_mod_cast Nat.sum_range_choose N
        apply Int.modEq_zero_iff_dvd.mp
        refine hs.trans ?_
        rw [e]
        exact Int.modEq_zero_iff_dvd.mpr (dvd_pow_self 2 (by omega))
      · have hi := inner_mod2 N n (by omega)
        apply Int.modEq_zero_iff_dvd.mp
        refine hi.trans (Int.modEq_zero_iff_dvd.mpr ?_)
        apply Dvd.dvd.mul_left
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp
        · apply Dvd.dvd.mul_left
          exact dvd_pow_self 2 (by omega)
  have h := modEq_sum key
  rw [sum_ite_eq', if_pos (mem_range.mpr (by omega))] at h
  unfold z
  exact h

theorem inner_mod3 (N n : ℕ) : inner N n ≡ A (N - n) n [ZMOD 3] := by
  unfold inner
  rw [sum_range_succ]
  have hd : (3 : ℤ) ∣ ∑ j ∈ range n, (n.choose j : ℤ) * 3 ^ (n * (n - j)) * A (N - n) j := by
    apply dvd_sum
    intro j hj
    have hj' : j < n := mem_range.mp hj
    apply Dvd.dvd.mul_right
    apply Dvd.dvd.mul_left
    exact dvd_pow_self 3 (Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by omega) (by omega)))
  have h := (Int.modEq_zero_iff_dvd.mpr hd).add_right
    ((n.choose n : ℤ) * 3 ^ (n * (n - n)) * A (N - n) n)
  have e : (n.choose n : ℤ) * 3 ^ (n * (n - n)) * A (N - n) n = A (N - n) n := by simp
  rw [e, zero_add] at h
  rw [e]
  exact h

theorem y_eq (M : ℕ) :
    ∑ n ∈ range (M + 1 + 1), ((M + 1).choose n : ℤ) * (-1) ^ (M + 1 - n) * A (M + 1 - n) n
      = (1 - ((M : ℤ) + 1)) ^ M := by
  rw [sum_range_succ']
  have h0 : A (M + 1 - 0) ((0 : ℕ) : ℤ) = 0 := by simp [A]
  rw [h0, mul_zero, add_zero, show (1 - ((M : ℤ) + 1)) = 1 + (-((M : ℤ) + 1)) by ring, add_pow]
  apply sum_congr rfl
  intro m hm
  have hm' : m ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hm)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm'
  rw [Nat.add_sub_add_right, Nat.add_sub_cancel_left, one_pow, one_mul]
  cases d with
  | zero => simp [A]
  | succ d =>
    have hc := Nat.add_one_mul_choose_eq (m + (d + 1)) m
    have hc' : (((m + (d + 1) + 1).choose (m + 1) : ℕ) : ℤ) * ((m : ℤ) + 1)
        = ((m : ℤ) + ((d : ℤ) + 1) + 1) * ((m + (d + 1)).choose m : ℕ) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) hc
      push_cast at h
      linarith
    have hA : A (d + 1) ((m + 1 : ℕ) : ℤ) = ((m : ℤ) + 1) * ((m : ℤ) + 1 + ((d : ℤ) + 1)) ^ d := by
      simp [A]
    rw [hA]
    have hneg : (-((m : ℤ) + ((d : ℤ) + 1) + 1)) ^ (d + 1) =
        (-1) ^ (d + 1) * ((m : ℤ) + ((d : ℤ) + 1) + 1) ^ (d + 1) := neg_pow _ _
    push_cast
    linear_combination ((-1 : ℤ) ^ (d + 1) * ((m : ℤ) + 1 + ((d : ℤ) + 1)) ^ d) * hc' -
      (((m + (d + 1)).choose m : ℕ) : ℤ) * hneg

theorem z_mod3 (M : ℕ) : z (M + 1) ≡ (1 - ((M : ℤ) + 1)) ^ M [ZMOD 3] := by
  have key : ∀ n ∈ range (M + 1 + 1),
      ((M + 1).choose n : ℤ) * (-1) ^ (M + 1 - n) * inner (M + 1) n ≡
        ((M + 1).choose n : ℤ) * (-1) ^ (M + 1 - n) * A (M + 1 - n) n [ZMOD 3] :=
    fun n _ => (inner_mod3 (M + 1) n).mul_left _
  have h := modEq_sum key
  rw [y_eq] at h
  unfold z
  exact h

theorem z_mod6 (N : ℕ) (hN : 6 ≤ N) : z N % 6 =
    if N % 6 = 0 then 4 else if N % 6 = 1 then 3 else if N % 6 = 2 then 2
    else if N % 6 = 3 then 1 else if N % 6 = 4 then 0 else 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h2 : z (M + 1) % 2 = ((M + 1 : ℕ) : ℤ) % 2 := z_mod2 (M + 1) (by omega)
  have h3 : z (M + 1) % 3 = ((1 - ((M : ℤ) + 1)) ^ M) % 3 := z_mod3 M
  have hp : ((1 - ((M : ℤ) + 1)) ^ M) % 3 =
      if M % 3 = 2 then 1 else if M % 3 = 0 then 0 else if M % 2 = 1 then 2 else 1 := by
    split_ifs with a b c
    · have e : (1 - ((M : ℤ) + 1)) ≡ 1 [ZMOD 3] := by unfold Int.ModEq; omega
      have h := e.pow M
      rw [one_pow] at h
      unfold Int.ModEq at h
      omega
    · have e : (1 - ((M : ℤ) + 1)) ≡ 0 [ZMOD 3] := by unfold Int.ModEq; omega
      have h := e.pow M
      rw [zero_pow (by omega)] at h
      unfold Int.ModEq at h
      omega
    · have e : (1 - ((M : ℤ) + 1)) ≡ -1 [ZMOD 3] := by unfold Int.ModEq; omega
      have h := e.pow M
      rw [Odd.neg_one_pow (Nat.odd_iff.mpr c)] at h
      unfold Int.ModEq at h
      omega
    · have e : (1 - ((M : ℤ) + 1)) ≡ -1 [ZMOD 3] := by unfold Int.ModEq; omega
      have h := e.pow M
      rw [Even.neg_one_pow (Nat.even_iff.mpr (by omega))] at h
      unfold Int.ModEq at h
      omega
  rw [hp] at h3
  push_cast at h2
  split_ifs at h3 ⊢ <;> omega

end A386

theorem OMA.solution : type_of% @OMA.S_oeis_a386656.main :=
  fun n hn => ⟨A386.z n, A386.a_cast n, A386.z_mod6 n hn⟩
