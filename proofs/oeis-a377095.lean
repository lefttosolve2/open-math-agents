import OMAStatements.S_oeis_a377095
import Mathlib

namespace OMA.S_oeis_a377095.Proof

open PowerSeries Finset

/-!
We prove Paul D. Hanna's conjecture for OEIS A377095:
if `A ∈ ℚ⟦X⟧` satisfies `constantCoeff A = 1`, `coeff 1 A = 1`,
`coeff (2n) (A^(3n)) = 3` (`n ≥ 1`), and
`coeff (2n+1) (A^(3n+1)) = coeff (2n+1) (A^(3n+2))` (`n ≥ 1`), then
`coeff (2n+1) (A^(3n+1)) = (-1)^n * (3n + 2) * ∏ k ∈ Icc 1 n, (3k + 1)`.

Proof:
1. Uniqueness: any two such series `A, B` are equal (by strong induction on `m`).
2. Formal Lagrange inversion over `ℚ⟦X⟧`: if `constantCoeff W = 1`, then for any `F ∈ ℚ⟦X⟧`,
   `coeff m F = coeff m (F.subst (X * W) * (1 + X * W' * W⁻¹) * (W⁻¹)^m)`.
3. Construct `O` explicitly with `coeff (2n+1) O = (1/2) * (-1)^n * ∏_{k=1}^n (3k+1)`,
   satisfying `2 * O + 5 * X^2 * O + 3 * X^3 * O' = X`, and construct the even series `E`
   with `constantCoeff E = 1` and `E^2 = O^2 + (1 - X^2)⁻¹`.
4. Set `u = E + O`, `W = u^3`, let `Z` be the compositional inverse of `X * W`, and set
   `A₀ = (u^2).subst Z`. Since `u * (E - O) = (1 - X^2)⁻¹`, `u⁻¹ = (1 - X^2) * (E - O)`,
   from which Lagrange inversion directly verifies both defining equations for `A₀` and
   evaluates `coeff (2n+1) (A₀^(3n+1)) = coeff (2n+1) (O + 3 * X * O')`.
-/

/-! ### Part 1: Uniqueness of `A` -/

private lemma coeff_mul_of_eq_lt {P R : PowerSeries ℚ} {m : ℕ}
    (hP : ∀ j < m, coeff j P = 0) :
    coeff m (P * R) = coeff m P * constantCoeff R := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (m, 0)]
  · simp [coeff_zero_eq_constantCoeff]
  · intro x hx hne
    have hsum : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hlt : x.1 < m := by
      by_contra hge
      have h1 : x.1 = m := by omega
      have h2 : x.2 = 0 := by omega
      exact hne (Prod.ext h1 h2)
    rw [hP x.1 hlt, zero_mul]
  · intro h; exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero m))).elim

private lemma coeff_mul_right_of_eq_lt {P Q : PowerSeries ℚ} {m : ℕ}
    (hQ : ∀ j < m, coeff j Q = 0) :
    coeff m (P * Q) = constantCoeff P * coeff m Q := by
  rw [mul_comm, coeff_mul_of_eq_lt hQ, mul_comm]

private lemma coeff_pow_eq_of_eq_lt {A B : PowerSeries ℚ} {m : ℕ}
    (h : ∀ j < m, coeff j A = coeff j B) (r : ℕ) :
    ∀ j < m, coeff j (A ^ r) = coeff j (B ^ r) := by
  induction r with
  | zero => intro j _; simp
  | succ r ih =>
    intro j hj
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [ih x.1 (by omega), h x.2 (by omega)]

private lemma coeff_pow_sub_of_eq_lt {A B : PowerSeries ℚ} {m : ℕ}
    (hA0 : constantCoeff A = 1) (hB0 : constantCoeff B = 1)
    (h : ∀ j < m, coeff j A = coeff j B) (r : ℕ) :
    coeff m (A ^ r) - coeff m (B ^ r) = (r : ℚ) * (coeff m A - coeff m B) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hdiff : A ^ (r + 1) - B ^ (r + 1) = (A - B) * A ^ r + B * (A ^ r - B ^ r) := by ring
    have h1 : ∀ j < m, coeff j (A - B) = 0 := by
      intro j hj; rw [map_sub, h j hj, sub_self]
    have h2 : ∀ j < m, coeff j (A ^ r - B ^ r) = 0 := by
      intro j hj; rw [map_sub, coeff_pow_eq_of_eq_lt h r j hj, sub_self]
    have hcc : constantCoeff (A ^ r) = 1 := by rw [map_pow, hA0, one_pow]
    calc coeff m (A ^ (r + 1)) - coeff m (B ^ (r + 1))
        = coeff m (A ^ (r + 1) - B ^ (r + 1)) := (map_sub _ _ _).symm
      _ = coeff m ((A - B) * A ^ r) + coeff m (B * (A ^ r - B ^ r)) := by
          rw [hdiff, map_add]
      _ = coeff m (A - B) * constantCoeff (A ^ r) + constantCoeff B * coeff m (A ^ r - B ^ r) := by
          rw [coeff_mul_of_eq_lt h1, coeff_mul_right_of_eq_lt h2]
      _ = (coeff m A - coeff m B) * 1 + 1 * ((r : ℚ) * (coeff m A - coeff m B)) := by
          rw [hcc, hB0, map_sub, map_sub, ih]
      _ = ((r + 1 : ℕ) : ℚ) * (coeff m A - coeff m B) := by push_cast; ring

private lemma unique_A {A B : PowerSeries ℚ}
    (hA0 : constantCoeff A = 1) (hA1 : coeff 1 A = 1)
    (hAe : ∀ n : ℕ, 1 ≤ n → coeff (2 * n) (A ^ (3 * n)) = 3)
    (hAo : ∀ n : ℕ, 1 ≤ n → coeff (2 * n + 1) (A ^ (3 * n + 1)) = coeff (2 * n + 1) (A ^ (3 * n + 2)))
    (hB0 : constantCoeff B = 1) (hB1 : coeff 1 B = 1)
    (hBe : ∀ n : ℕ, 1 ≤ n → coeff (2 * n) (B ^ (3 * n)) = 3)
    (hBo : ∀ n : ℕ, 1 ≤ n → coeff (2 * n + 1) (B ^ (3 * n + 1)) = coeff (2 * n + 1) (B ^ (3 * n + 2))) :
    A = B := by
  ext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simpa [coeff_zero_eq_constantCoeff] using hA0.trans hB0.symm
    | 1 => exact hA1.trans hB1.symm
    | m + 2 =>
      rcases Nat.even_or_odd (m + 2) with ⟨n, hn⟩ | ⟨n, hn⟩
      · have hn2 : m + 2 = 2 * n := by omega
        have hn1 : 1 ≤ n := by omega
        have hsub := coeff_pow_sub_of_eq_lt hA0 hB0 ih (3 * n)
        rw [hn2, hAe n hn1, hBe n hn1, sub_self] at hsub
        have h3n : ((3 * n : ℕ) : ℚ) ≠ 0 := by positivity
        have hzero : coeff (2 * n) A - coeff (2 * n) B = 0 := by
          rcases mul_eq_zero.mp hsub.symm with h | h
          · exact (h3n h).elim
          · exact h
        rw [hn2]; linarith
      · have hn2 : m + 2 = 2 * n + 1 := by omega
        have hn1 : 1 ≤ n := by omega
        have hsub1 := coeff_pow_sub_of_eq_lt hA0 hB0 ih (3 * n + 1)
        have hsub2 := coeff_pow_sub_of_eq_lt hA0 hB0 ih (3 * n + 2)
        rw [hn2] at hsub1 hsub2 ⊢
        rw [hAo n hn1, hBo n hn1] at hsub1
        push_cast at hsub1 hsub2
        linarith

/-! ### Part 2: Formal Power Series Helpers (Derivative, Units, Sqrt, Reversion, Lagrange) -/

private lemma derivative_mul' (f g : PowerSeries ℚ) :
    derivative ℚ (f * g) = derivative ℚ f * g + f * derivative ℚ g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (derivative ℚ f) g, add_comm]

private lemma inv_mul_cancel_of_cc {W : PowerSeries ℚ} (hW : constantCoeff W = 1) :
    W * W⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel W (by rw [hW]; exact one_ne_zero)

private lemma mul_inv_cancel_of_cc {W : PowerSeries ℚ} (hW : constantCoeff W = 1) :
    W⁻¹ * W = 1 := by
  rw [mul_comm]; exact inv_mul_cancel_of_cc hW

private lemma constantCoeff_inv_of_cc {W : PowerSeries ℚ} (hW : constantCoeff W = 1) :
    constantCoeff W⁻¹ = 1 := by
  have h := congrArg constantCoeff (inv_mul_cancel_of_cc hW)
  simp only [map_mul, map_one, hW, one_mul] at h
  exact h

private lemma derivative_inv_of_cc {W : PowerSeries ℚ} (hW : constantCoeff W = 1) :
    derivative ℚ W⁻¹ = -derivative ℚ W * W⁻¹ ^ 2 := by
  have h := congrArg (derivative ℚ) (inv_mul_cancel_of_cc hW)
  rw [derivative_mul', Derivation.map_one_eq_zero] at h
  have hmul : W * W⁻¹ = 1 := inv_mul_cancel_of_cc hW
  calc derivative ℚ W⁻¹
      = (W * W⁻¹) * derivative ℚ W⁻¹ := by rw [hmul, one_mul]
    _ = (derivative ℚ W * W⁻¹ + W * derivative ℚ W⁻¹) * W⁻¹ - derivative ℚ W * W⁻¹ ^ 2 := by ring
    _ = 0 * W⁻¹ - derivative ℚ W * W⁻¹ ^ 2 := by rw [h]
    _ = -derivative ℚ W * W⁻¹ ^ 2 := by ring

private lemma coeff_X_pow_mul' (k : ℕ) (f : PowerSeries ℚ) (m : ℕ) :
    coeff m (X ^ k * f) = if k ≤ m then coeff (m - k) f else 0 := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    cases m with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, ih m]
      by_cases h : k ≤ m
      · have h1 : k + 1 ≤ m + 1 := by omega
        have h2 : m + 1 - (k + 1) = m - k := by omega
        simp [h, h1, h2]
      · have h1 : ¬ k + 1 ≤ m + 1 := by omega
        simp [h, h1]

private lemma lagrange_coeff_X_pow {W : PowerSeries ℚ} (hW : constantCoeff W = 1) (k m : ℕ) :
    coeff m ((X * W) ^ k * (1 + X * derivative ℚ W * W⁻¹) * W⁻¹ ^ m) =
      if k = m then 1 else 0 := by
  have hWW : W * W⁻¹ = 1 := inv_mul_cancel_of_cc hW
  by_cases hlt : m < k
  · rw [if_neg (by omega)]
    rw [mul_pow, mul_assoc, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
  · by_cases heq : k = m
    · subst heq
      rw [if_pos rfl]
      have h1 : (X * W) ^ k * (1 + X * derivative ℚ W * W⁻¹) * W⁻¹ ^ k =
          X ^ k * 1 + X ^ (k + 1) * (derivative ℚ W * W⁻¹) := by
        have hcancel : W ^ k * W⁻¹ ^ k = 1 := by rw [← mul_pow, hWW, one_pow]
        calc (X * W) ^ k * (1 + X * derivative ℚ W * W⁻¹) * W⁻¹ ^ k
            = X ^ k * (W ^ k * W⁻¹ ^ k) * (1 + X * derivative ℚ W * W⁻¹) := by rw [mul_pow]; ring
          _ = X ^ k * 1 * (1 + X * derivative ℚ W * W⁻¹) := by rw [hcancel]
          _ = X ^ k * 1 + X ^ (k + 1) * (derivative ℚ W * W⁻¹) := by rw [pow_succ]; ring
      rw [h1, map_add, coeff_X_pow_mul', coeff_X_pow_mul',
          if_pos (le_refl k), if_neg (by omega : ¬ k + 1 ≤ k), Nat.sub_self]
      simp
    · rw [if_neg heq]
      set d : ℕ := m - k
      have hd_pos : 1 ≤ d := by omega
      have hm_eq : m = k + d := by omega
      have hrew : (X * W) ^ k * (1 + X * derivative ℚ W * W⁻¹) * W⁻¹ ^ m =
          X ^ k * W⁻¹ ^ d + X ^ (k + 1) * (derivative ℚ W * W⁻¹ ^ (d + 1)) := by
        have hcancel : W ^ k * W⁻¹ ^ k = 1 := by rw [← mul_pow, hWW, one_pow]
        rw [hm_eq, pow_add W⁻¹ k d, mul_pow]
        calc X ^ k * W ^ k * (1 + X * derivative ℚ W * W⁻¹) * (W⁻¹ ^ k * W⁻¹ ^ d)
            = X ^ k * (W ^ k * W⁻¹ ^ k) * (W⁻¹ ^ d + X * derivative ℚ W * (W⁻¹ ^ d * W⁻¹)) := by ring
          _ = X ^ k * 1 * (W⁻¹ ^ d + X * derivative ℚ W * W⁻¹ ^ (d + 1)) := by rw [hcancel, ← pow_succ]
          _ = X ^ k * W⁻¹ ^ d + X ^ (k + 1) * (derivative ℚ W * W⁻¹ ^ (d + 1)) := by rw [pow_succ]; ring
      rw [hrew, map_add, coeff_X_pow_mul', coeff_X_pow_mul',
          if_pos (by omega : k ≤ m), if_pos (by omega : k + 1 ≤ m)]
      have hsub1 : m - k = d := rfl
      have hsub2 : m - (k + 1) = d - 1 := by omega
      rw [hsub1, hsub2]
      -- Now prove coeff d (W⁻¹ ^ d) + coeff (d - 1) (derivative ℚ W * W⁻¹ ^ (d + 1)) = 0
      have hder := PowerSeries.derivative_pow W⁻¹ d
      rw [derivative_inv_of_cc hW] at hder
      have hpow_eq : W⁻¹ ^ (d - 1) * (-derivative ℚ W * W⁻¹ ^ 2) =
          -(derivative ℚ W * W⁻¹ ^ (d + 1)) := by
        have h1 : W⁻¹ ^ (d - 1) * W⁻¹ ^ 2 = W⁻¹ ^ (d + 1) := by
          rw [← pow_add, show d - 1 + 2 = d + 1 by omega]
        calc W⁻¹ ^ (d - 1) * (-derivative ℚ W * W⁻¹ ^ 2)
            = -(derivative ℚ W * (W⁻¹ ^ (d - 1) * W⁻¹ ^ 2)) := by ring
          _ = -(derivative ℚ W * W⁻¹ ^ (d + 1)) := by rw [h1]
      rw [mul_assoc, hpow_eq] at hder
      have hc := congrArg (coeff (d - 1)) hder
      rw [PowerSeries.coeff_derivative, show d - 1 + 1 = d by omega] at hc
      have hc2 : coeff (d - 1) ((d : PowerSeries ℚ) * -(derivative ℚ W * W⁻¹ ^ (d + 1))) =
          -(d : ℚ) * coeff (d - 1) (derivative ℚ W * W⁻¹ ^ (d + 1)) := by
        rw [show (d : PowerSeries ℚ) * -(derivative ℚ W * W⁻¹ ^ (d + 1)) =
            C (-(d : ℚ)) * (derivative ℚ W * W⁻¹ ^ (d + 1)) by
              rw [map_neg, map_natCast]; ring]
        rw [PowerSeries.coeff_C_mul]
      rw [hc2] at hc
      have hd_cast : ((d - 1 : ℕ) : ℚ) + 1 = (d : ℚ) := by
        have : (d - 1 : ℕ) + 1 = d := by omega
        exact_mod_cast this
      rw [hd_cast] at hc
      have hd_ne : (d : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hd_ne
      linarith

private lemma hasSubst_X_mul (W : PowerSeries ℚ) : PowerSeries.HasSubst (X * W) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by
    change constantCoeff (X * W) = 0
    rw [map_mul, PowerSeries.constantCoeff_X, zero_mul])

private lemma subst_C' {a : PowerSeries ℚ} (r : ℚ) : PowerSeries.subst a (C r) = C r :=
  PowerSeries.subst_C r

private lemma subst_sum {a : PowerSeries ℚ} (ha : PowerSeries.HasSubst a)
    {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) :
    PowerSeries.subst a (∑ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.subst a (f i) := by
  have h0 : PowerSeries.subst a (0 : PowerSeries ℚ) = 0 := by
    rw [← map_zero (C (R := ℚ)), subst_C', map_zero]
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, PowerSeries.subst_add ha, ih]

private lemma subst_comp_subst' {a b : PowerSeries ℚ}
    (ha0 : constantCoeff a = 0) (hb0 : constantCoeff b = 0) (f : PowerSeries ℚ) :
    PowerSeries.subst b (PowerSeries.subst a f) = PowerSeries.subst (PowerSeries.subst b a) f := by
  have ha : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha0
  have hb : PowerSeries.HasSubst b := PowerSeries.HasSubst.of_constantCoeff_zero hb0
  rcases PowerSeries.X_dvd_iff.mpr ha0 with ⟨a1, ha1⟩
  rcases PowerSeries.X_dvd_iff.mpr hb0 with ⟨b1, hb1⟩
  have hab_dvd : X ∣ PowerSeries.subst b a := by
    rw [ha1, PowerSeries.subst_mul hb, PowerSeries.subst_X hb, hb1, mul_assoc]
    exact dvd_mul_right X _
  have hab0 : constantCoeff (PowerSeries.subst b a) = 0 := PowerSeries.X_dvd_iff.mp hab_dvd
  have hab : PowerSeries.HasSubst (PowerSeries.subst b a) := PowerSeries.HasSubst.of_constantCoeff_zero hab0
  rcases hab_dvd with ⟨c1, hc1⟩
  ext m
  let P : PowerSeries ℚ := ∑ k ∈ Finset.range (m + 1), C (coeff k f) * X ^ k
  have hRdvd : X ^ (m + 1) ∣ (f - P) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    simp only [P, map_sub, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro h; exact (h (Finset.mem_range.mpr hk)).elim
  rcases hRdvd with ⟨Q, hQ⟩
  have hsplit : f = P + X ^ (m + 1) * Q := by rw [← hQ]; ring
  have hL0 : coeff m (PowerSeries.subst b (PowerSeries.subst a (X ^ (m + 1) * Q))) = 0 := by
    rw [PowerSeries.subst_mul ha, PowerSeries.subst_pow ha, PowerSeries.subst_X ha,
        PowerSeries.subst_mul hb, PowerSeries.subst_pow hb, hc1, mul_pow, mul_assoc,
        coeff_X_pow_mul', if_neg (by omega)]
  have hR0 : coeff m (PowerSeries.subst (PowerSeries.subst b a) (X ^ (m + 1) * Q)) = 0 := by
    rw [PowerSeries.subst_mul hab, PowerSeries.subst_pow hab, PowerSeries.subst_X hab,
        hc1, mul_pow, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
  have hPeq : PowerSeries.subst b (PowerSeries.subst a P) =
      PowerSeries.subst (PowerSeries.subst b a) P := by
    dsimp only [P]
    rw [subst_sum ha, subst_sum hb, subst_sum hab]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.subst_mul ha, subst_C', PowerSeries.subst_pow ha, PowerSeries.subst_X ha,
        PowerSeries.subst_mul hb, subst_C', PowerSeries.subst_pow hb,
        PowerSeries.subst_mul hab, subst_C', PowerSeries.subst_pow hab, PowerSeries.subst_X hab]
  calc coeff m (PowerSeries.subst b (PowerSeries.subst a f))
      = coeff m (PowerSeries.subst b (PowerSeries.subst a (P + X ^ (m + 1) * Q))) := by rw [← hsplit]
    _ = coeff m (PowerSeries.subst b (PowerSeries.subst a P)) +
        coeff m (PowerSeries.subst b (PowerSeries.subst a (X ^ (m + 1) * Q))) := by
          rw [PowerSeries.subst_add ha, PowerSeries.subst_add hb, map_add]
    _ = coeff m (PowerSeries.subst (PowerSeries.subst b a) P) := by rw [hL0, add_zero, hPeq]
    _ = coeff m (PowerSeries.subst (PowerSeries.subst b a) P) +
        coeff m (PowerSeries.subst (PowerSeries.subst b a) (X ^ (m + 1) * Q)) := by rw [hR0, add_zero]
    _ = coeff m (PowerSeries.subst (PowerSeries.subst b a) (P + X ^ (m + 1) * Q)) := by
          rw [PowerSeries.subst_add hab, map_add]
    _ = coeff m (PowerSeries.subst (PowerSeries.subst b a) f) := by rw [← hsplit]

private lemma subst_X_self' (f : PowerSeries ℚ) : PowerSeries.subst X f = f := by
  have hhs : PowerSeries.HasSubst (X : PowerSeries ℚ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (PowerSeries.constantCoeff_X)
  ext m
  let P : PowerSeries ℚ := ∑ k ∈ Finset.range (m + 1), C (coeff k f) * X ^ k
  have hRdvd : X ^ (m + 1) ∣ (f - P) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    simp only [P, map_sub, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro h; exact (h (Finset.mem_range.mpr hk)).elim
  rcases hRdvd with ⟨Q, hQ⟩
  have hsplit : f = P + X ^ (m + 1) * Q := by rw [← hQ]; ring
  have hR0 : coeff m (PowerSeries.subst (X : PowerSeries ℚ) (X ^ (m + 1) * Q)) = 0 := by
    rw [PowerSeries.subst_mul hhs, PowerSeries.subst_pow hhs, PowerSeries.subst_X hhs,
        coeff_X_pow_mul', if_neg (by omega)]
  have hP0 : PowerSeries.subst (X : PowerSeries ℚ) P = P := by
    dsimp only [P]
    rw [subst_sum hhs]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.subst_mul hhs, subst_C', PowerSeries.subst_pow hhs, PowerSeries.subst_X hhs]
  have hR1 : coeff m (X ^ (m + 1) * Q) = 0 := by
    rw [coeff_X_pow_mul', if_neg (by omega)]
  calc coeff m (PowerSeries.subst X f)
      = coeff m (PowerSeries.subst X (P + X ^ (m + 1) * Q)) := by rw [← hsplit]
    _ = coeff m (PowerSeries.subst X P) + coeff m (PowerSeries.subst X (X ^ (m + 1) * Q)) := by
          rw [PowerSeries.subst_add hhs, map_add]
    _ = coeff m P := by rw [hP0, hR0, add_zero]
    _ = coeff m P + coeff m (X ^ (m + 1) * Q) := by rw [hR1, add_zero]
    _ = coeff m (P + X ^ (m + 1) * Q) := (map_add _ _ _).symm
    _ = coeff m f := by rw [← hsplit]

private lemma lagrange_coeff {W : PowerSeries ℚ} (hW : constantCoeff W = 1)
    (F : PowerSeries ℚ) (m : ℕ) :
    coeff m F = coeff m (F.subst (X * W) * (1 + X * derivative ℚ W * W⁻¹) * W⁻¹ ^ m) := by
  let P : PowerSeries ℚ := ∑ k ∈ Finset.range (m + 1), C (coeff k F) * X ^ k
  let R : PowerSeries ℚ := F - P
  have hR_zero : ∀ k < m + 1, coeff k R = 0 := by
    intro k hk
    have hk' : k ∈ Finset.range (m + 1) := Finset.mem_range.mpr hk
    simp only [R, P, map_sub, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro h; exact (h hk').elim
  have hRdvd : X ^ (m + 1) ∣ R := PowerSeries.X_pow_dvd_iff.mpr hR_zero
  rcases hRdvd with ⟨Q, hQ⟩
  have hhs := hasSubst_X_mul W
  have hF_eq : F = P + X ^ (m + 1) * Q := by rw [← hQ]; dsimp [R]; ring
  have hR_sub : (X ^ (m + 1) * Q).subst (X * W) = X ^ (m + 1) * (W ^ (m + 1) * Q.subst (X * W)) := by
    rw [PowerSeries.subst_mul hhs, PowerSeries.subst_pow hhs, PowerSeries.subst_X hhs, mul_pow]
    ring
  have hR_coeff : coeff m ((X ^ (m + 1) * Q).subst (X * W) *
      (1 + X * derivative ℚ W * W⁻¹) * W⁻¹ ^ m) = 0 := by
    rw [hR_sub, mul_assoc, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
  have hP_sub : P.subst (X * W) = ∑ k ∈ Finset.range (m + 1), C (coeff k F) * (X * W) ^ k := by
    dsimp only [P]
    rw [subst_sum hhs]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.subst_mul hhs, subst_C', PowerSeries.subst_pow hhs, PowerSeries.subst_X hhs]
  conv_rhs => rw [hF_eq]
  rw [PowerSeries.subst_add hhs, add_mul, add_mul, map_add, hR_coeff, add_zero]
  rw [hP_sub, Finset.sum_mul, Finset.sum_mul, map_sum]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      coeff m (C (coeff k F) * (X * W) ^ k * (1 + X * derivative ℚ W * W⁻¹) * W⁻¹ ^ m) =
        if k = m then coeff k F else 0 := by
    intro k _
    rw [mul_assoc (C (coeff k F)), mul_assoc (C (coeff k F)), PowerSeries.coeff_C_mul,
        lagrange_coeff_X_pow hW k m]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (m + 1)) m (fun k => coeff k F),
      if_pos (Finset.mem_range.mpr (Nat.lt_succ_self m))]

/-! ### Part 3: Square Root and Series Reversion over `ℚ⟦X⟧` -/

private noncomputable def sqrtCoeff (H : PowerSeries ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (coeff (n + 1) H - ∑ i ∈ Finset.Ioo 0 (n + 1),
      if _ : 0 < i ∧ i < n + 1 then sqrtCoeff H i * sqrtCoeff H (n + 1 - i) else 0) / 2
termination_by n => n

private lemma sqrtCoeff_succ (H : PowerSeries ℚ) (n : ℕ) :
    sqrtCoeff H (n + 1) =
      (coeff (n + 1) H - ∑ i ∈ Finset.Ioo 0 (n + 1), sqrtCoeff H i * sqrtCoeff H (n + 1 - i)) / 2 := by
  rw [sqrtCoeff]
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dif_pos (Finset.mem_Ioo.mp hi)]

private noncomputable def sqrtPS (H : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (sqrtCoeff H)

private lemma constantCoeff_sqrtPS (H : PowerSeries ℚ) : constantCoeff (sqrtPS H) = 1 := by
  simp [sqrtPS, sqrtCoeff]

private lemma sqrtPS_sq {H : PowerSeries ℚ} (hH : constantCoeff H = 1) :
    sqrtPS H ^ 2 = H := by
  ext n
  rw [sq, PowerSeries.coeff_mul]
  cases n with
  | zero =>
    simp [sqrtPS, sqrtCoeff, coeff_zero_eq_constantCoeff, hH]
  | succ n =>
    have hsplit : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), coeff x.1 (sqrtPS H) * coeff x.2 (sqrtPS H) =
        coeff 0 (sqrtPS H) * coeff (n + 1) (sqrtPS H) +
        coeff (n + 1) (sqrtPS H) * coeff 0 (sqrtPS H) +
        ∑ i ∈ Finset.Ioo 0 (n + 1), coeff i (sqrtPS H) * coeff (n + 1 - i) (sqrtPS H) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (sqrtPS H) * coeff j (sqrtPS H))]
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hIoo : ∑ i ∈ Finset.range n, coeff (i + 1) (sqrtPS H) * coeff (n + 1 - (i + 1)) (sqrtPS H) =
          ∑ i ∈ Finset.Ioo 0 (n + 1), coeff i (sqrtPS H) * coeff (n + 1 - i) (sqrtPS H) := by
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ioo]; omega
        · intro a _ b _ h; omega
        · intro b hb; simp only [Finset.mem_Ioo] at hb
          exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rfl
      simp only [Nat.sub_zero, Nat.sub_self]
      rw [hIoo]; ring
    rw [hsplit]
    simp only [sqrtPS, PowerSeries.coeff_mk, sqrtCoeff_succ]
    simp only [sqrtCoeff]
    ring

private lemma sqrtPS_even {H : PowerSeries ℚ} (hHeven : ∀ k : ℕ, coeff (2 * k + 1) H = 0) :
    ∀ k : ℕ, coeff (2 * k + 1) (sqrtPS H) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    simp only [sqrtPS, PowerSeries.coeff_mk, sqrtCoeff_succ]
    rw [hHeven k]
    have hsum0 : ∑ i ∈ Finset.Ioo 0 (2 * k + 1), sqrtCoeff H i * sqrtCoeff H (2 * k + 1 - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [Finset.mem_Ioo] at hi
      rcases Nat.even_or_odd i with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hodd : 2 * k + 1 - i = 2 * (k - r) + 1 := by omega
        rw [hodd]
        have hlt : k - r < k := by omega
        have := ih (k - r) hlt
        simp only [sqrtPS, PowerSeries.coeff_mk] at this
        rw [this, mul_zero]
      · have hlt : r < k := by omega
        have := ih r hlt
        simp only [sqrtPS, PowerSeries.coeff_mk] at this
        rw [hr, this, zero_mul]
    rw [hsum0]; ring

-- Series reversion of `X * W` where `constantCoeff W = 1`
private noncomputable def revCoeff (W : PowerSeries ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    -(∑ k ∈ Finset.Icc 2 (n + 2), coeff k (X * W) *
      coeff (n + 2) ((PowerSeries.mk fun j => if j < n + 2 then revCoeff W j else 0) ^ k))
termination_by n => n

private noncomputable def revPS (W : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (revCoeff W)

private lemma constantCoeff_revPS (W : PowerSeries ℚ) : constantCoeff (revPS W) = 0 := by
  simp [revPS, revCoeff]

private lemma hasSubst_revPS (W : PowerSeries ℚ) : PowerSeries.HasSubst (revPS W) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_revPS W)

private lemma coeff_pow_trunc {Z : PowerSeries ℚ} (hZ0 : constantCoeff Z = 0) (k m : ℕ) (hk : 2 ≤ k) :
    coeff m (Z ^ k) = coeff m ((PowerSeries.mk fun j => if j < m then coeff j Z else 0) ^ k) := by
  let Z' : PowerSeries ℚ := PowerSeries.mk fun j => if j < m then coeff j Z else 0
  have hZ'0 : constantCoeff Z' = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    by_cases hm : 0 < m
    · simp [Z', hm, coeff_zero_eq_constantCoeff, hZ0]
    · simp [Z', hm]
  have hagree : ∀ j < m, coeff j Z = coeff j Z' := by
    intro j hj; simp [Z', hj]
  have hpow0 : ∀ r : ℕ, 1 ≤ r → constantCoeff (Z ^ r) = 0 ∧ constantCoeff (Z' ^ r) = 0 := by
    intro r hr
    rw [map_pow, map_pow, hZ0, hZ'0, zero_pow (by omega)]
    exact ⟨rfl, rfl⟩
  have hstep : ∀ r : ℕ, 2 ≤ r → coeff m (Z ^ r) = coeff m (Z' ^ r) := by
    intro r hr
    rcases Nat.exists_eq_add_of_le hr with ⟨s, rfl⟩
    rw [show 2 + s = (s + 1) + 1 by omega, pow_succ Z (s + 1), pow_succ Z' (s + 1),
        PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hx1 : x.1 = 0
    · rw [hx1, coeff_zero_eq_constantCoeff,
          (hpow0 (s + 1) (by omega)).1, (hpow0 (s + 1) (by omega)).2, zero_mul, zero_mul]
    · by_cases hx2 : x.2 = 0
      · rw [hx2, coeff_zero_eq_constantCoeff, hZ0, hZ'0, mul_zero, mul_zero]
      · rw [coeff_pow_eq_of_eq_lt hagree (s + 1) x.1 (by omega), hagree x.2 (by omega)]
  exact hstep k hk

private lemma subst_revPS_right {W : PowerSeries ℚ} (hW : constantCoeff W = 1) :
    (X * W).subst (revPS W) = X := by
  have hhs := hasSubst_revPS W
  have hZ0 : constantCoeff (revPS W) = 0 := constantCoeff_revPS W
  have hXW0 : coeff 0 (X * W) = 0 := by simp [coeff_zero_eq_constantCoeff]
  have hXW1 : coeff 1 (X * W) = 1 := by simp [PowerSeries.coeff_succ_X_mul, hW]
  ext m
  -- Expand coeff m ((X * W).subst (revPS W)) via truncation at m + 1
  have hsub_eq : coeff m ((X * W).subst (revPS W)) =
      ∑ k ∈ Finset.range (m + 1), coeff k (X * W) * coeff m (revPS W ^ k) := by
    let P : PowerSeries ℚ := ∑ k ∈ Finset.range (m + 1), C (coeff k (X * W)) * X ^ k
    have hRdvd : X ^ (m + 1) ∣ (X * W - P) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro k hk
      simp only [P, map_sub, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro h; exact (h (Finset.mem_range.mpr hk)).elim
    rcases hRdvd with ⟨Q, hQ⟩
    have hsplit : X * W = P + X ^ (m + 1) * Q := by rw [← hQ]; ring
    have hZ_dvd : X ∣ revPS W := PowerSeries.X_dvd_iff.mpr hZ0
    rcases hZ_dvd with ⟨Z1, hZ1⟩
    have hR0 : coeff m ((X ^ (m + 1) * Q).subst (revPS W)) = 0 := by
      rw [PowerSeries.subst_mul hhs, PowerSeries.subst_pow hhs, PowerSeries.subst_X hhs,
          hZ1, mul_pow, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
    conv_lhs => rw [hsplit]
    rw [PowerSeries.subst_add hhs, map_add, hR0, add_zero]
    dsimp only [P]
    rw [subst_sum hhs, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerSeries.subst_mul hhs, subst_C', PowerSeries.subst_pow hhs,
        PowerSeries.subst_X hhs, PowerSeries.coeff_C_mul]
  rw [hsub_eq]
  match m with
  | 0 => simp [hXW0]
  | 1 => simp [Finset.sum_range_succ, hXW0, hXW1, revPS, revCoeff]
  | n + 2 =>
    have hsum_split : ∑ k ∈ Finset.range (n + 3), coeff k (X * W) * coeff (n + 2) (revPS W ^ k) =
        coeff 0 (X * W) * coeff (n + 2) (revPS W ^ 0) +
        coeff 1 (X * W) * coeff (n + 2) (revPS W ^ 1) +
        ∑ k ∈ Finset.Icc 2 (n + 2), coeff k (X * W) * coeff (n + 2) (revPS W ^ k) := by
      have hrange : Finset.range (n + 3) = insert 0 (insert 1 (Finset.Icc 2 (n + 2))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
    rw [hsum_split, hXW0, zero_mul, zero_add, hXW1, one_mul, pow_one]
    have hterms : ∀ k ∈ Finset.Icc 2 (n + 2),
        coeff (n + 2) (revPS W ^ k) =
          coeff (n + 2) ((PowerSeries.mk fun j => if j < n + 2 then revCoeff W j else 0) ^ k) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      simpa [revPS] using coeff_pow_trunc hZ0 k (n + 2) hk2
    rw [Finset.sum_congr rfl fun k hk => congrArg (coeff k (X * W) * ·) (hterms k hk)]
    simp only [revPS, PowerSeries.coeff_mk, revCoeff, PowerSeries.coeff_X,
      show ¬ (n + 2 = 1) by omega, ↓reduceIte]
    ring

private lemma subst_revPS_left {W : PowerSeries ℚ} (hW : constantCoeff W = 1) :
    (revPS W).subst (X * W) = X := by
  -- Use uniqueness of right inverse: let H = X * W, Z = revPS W, H(Z) = X.
  -- Notice Z has coeff 0 = 0, coeff 1 = 1, so Z = X * V with constantCoeff V = 1!
  have hZ0 : constantCoeff (revPS W) = 0 := constantCoeff_revPS W
  have hZ1 : coeff 1 (revPS W) = 1 := by simp [revPS, revCoeff]
  rcases PowerSeries.X_dvd_iff.mpr hZ0 with ⟨V, hV⟩
  have hV0 : constantCoeff V = 1 := by
    have := congrArg (coeff 1) hV
    simpa [hZ1, PowerSeries.coeff_succ_X_mul] using this.symm
  have hhsH := hasSubst_X_mul W
  have hhsZ := hasSubst_revPS W
  have hhsR := hasSubst_revPS V
  have hHZ : (X * W).subst (revPS W) = X := subst_revPS_right hW
  have hZR : (revPS W).subst (revPS V) = X := by rw [hV]; exact subst_revPS_right hV0
  -- Then revPS V = X.subst (revPS V) = ((X * W).subst (revPS W)).subst (revPS V)
  --            = (X * W).subst ((revPS W).subst (revPS V)) = (X * W).subst X = X * W!
  have hcomp : revPS V = X * W := by
    calc revPS V
        = PowerSeries.subst (revPS V) X := (PowerSeries.subst_X hhsR).symm
      _ = PowerSeries.subst (revPS V) (PowerSeries.subst (revPS W) (X * W)) := by rw [hHZ]
      _ = PowerSeries.subst (PowerSeries.subst (revPS V) (revPS W)) (X * W) :=
            subst_comp_subst' (constantCoeff_revPS W) (constantCoeff_revPS V) (X * W)
      _ = PowerSeries.subst X (X * W) := by rw [hZR]
      _ = X * W := subst_X_self' (X * W)
  rw [← hcomp]
  exact hZR

/-! ### Part 4: Explicit Construction of `O, E, u, A₀` -/

private def cSeq (n : ℕ) : ℚ :=
  (1 / 2 : ℚ) * (-1) ^ n * ∏ k ∈ Finset.Icc 1 n, (3 * (k : ℚ) + 1)

private lemma cSeq_zero : cSeq 0 = 1 / 2 := by
  simp [cSeq]

private lemma cSeq_succ (n : ℕ) : cSeq (n + 1) = -(3 * (n : ℚ) + 4) * cSeq n := by
  unfold cSeq
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp)]
  rw [pow_succ]
  push_cast
  ring

private noncomputable def O : PowerSeries ℚ :=
  PowerSeries.mk fun m => if m % 2 = 1 then cSeq (m / 2) else 0

private lemma O_even (k : ℕ) : coeff (2 * k) O = 0 := by
  simp [O, show (2 * k) % 2 = 0 by omega]

private lemma O_odd (k : ℕ) : coeff (2 * k + 1) O = cSeq k := by
  simp [O, show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]

private lemma O_ode : 2 * O + 5 * X ^ 2 * O + 3 * X ^ 3 * derivative ℚ O = X := by
  ext m
  have h1 : coeff m (2 * O) = 2 * coeff m O := by
    rw [show (2 : PowerSeries ℚ) * O = C 2 * O by rw [map_ofNat], PowerSeries.coeff_C_mul]
  have h2 : coeff m (5 * X ^ 2 * O) = 5 * (if 2 ≤ m then coeff (m - 2) O else 0) := by
    rw [show (5 : PowerSeries ℚ) * X ^ 2 * O = C 5 * (X ^ 2 * O) by rw [map_ofNat, mul_assoc],
        PowerSeries.coeff_C_mul, coeff_X_pow_mul']
  have h3 : coeff m (3 * X ^ 3 * derivative ℚ O) =
      3 * (if 3 ≤ m then coeff (m - 3) (derivative ℚ O) else 0) := by
    rw [show (3 : PowerSeries ℚ) * X ^ 3 * derivative ℚ O = C 3 * (X ^ 3 * derivative ℚ O) by
          rw [map_ofNat, mul_assoc],
        PowerSeries.coeff_C_mul, coeff_X_pow_mul']
  rw [map_add, map_add, h1, h2, h3, PowerSeries.coeff_X]
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm : m = 2 * k := by omega
    rw [hm, if_neg (by omega : ¬ 2 * k = 1), O_even k]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have h2le : 2 ≤ 2 * k := by omega
      have hsub2 : 2 * k - 2 = 2 * (k - 1) := by omega
      rw [if_pos h2le, hsub2, O_even (k - 1)]
      by_cases hk1 : k = 1
      · subst hk1; simp
      · have h3le : 3 ≤ 2 * k := by omega
        rw [if_pos h3le, PowerSeries.coeff_derivative, show 2 * k - 3 + 1 = 2 * (k - 1) by omega,
            O_even (k - 1)]
        ring
  · have hm : m = 2 * k + 1 := by omega
    rw [hm, O_odd k]
    cases k with
    | zero =>
      simp [cSeq_zero]
    | succ k =>
      have hne1 : ¬ (2 * (k + 1) + 1 = 1) := by omega
      have h2le : 2 ≤ 2 * (k + 1) + 1 := by omega
      have h3le : 3 ≤ 2 * (k + 1) + 1 := by omega
      have hsub2 : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
      have hsub3 : 2 * (k + 1) + 1 - 3 + 1 = 2 * k + 1 := by omega
      rw [if_neg hne1, if_pos h2le, if_pos h3le, hsub2, O_odd k,
          PowerSeries.coeff_derivative, hsub3, O_odd k, cSeq_succ k]
      have hcast : ((2 * (k + 1) + 1 - 3 : ℕ) : ℚ) + 1 = 2 * (k : ℚ) + 1 := by
        have : 2 * (k + 1) + 1 - 3 + 1 = 2 * k + 1 := by omega
        exact_mod_cast this
      rw [hcast]
      ring

private noncomputable def invOneSubX2 : PowerSeries ℚ :=
  PowerSeries.mk fun m => if m % 2 = 0 then 1 else 0

private lemma invOneSubX2_mul : (1 - X ^ 2) * invOneSubX2 = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  cases m with
  | zero => simp [invOneSubX2]
  | succ m =>
    cases m with
    | zero => simp [invOneSubX2]
    | succ m =>
      have h2 : 2 ≤ m + 2 := by omega
      rw [if_pos h2, show m + 2 - 2 = m by omega]
      simp only [invOneSubX2, PowerSeries.coeff_mk, PowerSeries.coeff_one,
        show ¬ (m + 2 = 0) by omega, ↓reduceIte, show (m + 2) % 2 = m % 2 by omega, sub_self]

private lemma invOneSubX2_odd (k : ℕ) : coeff (2 * k + 1) invOneSubX2 = 0 := by
  simp [invOneSubX2, show (2 * k + 1) % 2 = 1 by omega]

private lemma O_sq_even (k : ℕ) : coeff (2 * k + 1) (O ^ 2) = 0 := by
  rw [sq, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = 2 * k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rcases Nat.even_or_odd x.1 with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [show x.1 = 2 * r by omega, O_even r, zero_mul]
  · rw [show x.2 = 2 * (k - r) by omega, O_even (k - r), mul_zero]

private noncomputable def H_even : PowerSeries ℚ := O ^ 2 + invOneSubX2

private lemma constantCoeff_H_even : constantCoeff H_even = 1 := by
  rw [H_even, map_add, map_pow, ← coeff_zero_eq_constantCoeff, O_even 0]
  simp [invOneSubX2]

private noncomputable def E : PowerSeries ℚ := sqrtPS H_even

private lemma constantCoeff_E : constantCoeff E = 1 := constantCoeff_sqrtPS H_even

private lemma E_sq : E ^ 2 = O ^ 2 + invOneSubX2 := sqrtPS_sq constantCoeff_H_even

private lemma E_odd (k : ℕ) : coeff (2 * k + 1) E = 0 :=
  sqrtPS_even (fun k => by simp [H_even, O_sq_even k, invOneSubX2_odd k]) k

private noncomputable def u : PowerSeries ℚ := E + O

private noncomputable def uNeg : PowerSeries ℚ := E - O

private lemma constantCoeff_u : constantCoeff u = 1 := by
  rw [u, map_add, constantCoeff_E, ← coeff_zero_eq_constantCoeff, O_even 0, add_zero]

private lemma constantCoeff_uNeg : constantCoeff uNeg = 1 := by
  rw [uNeg, map_sub, constantCoeff_E, ← coeff_zero_eq_constantCoeff, O_even 0, sub_zero]

private lemma u_mul_uNeg : u * uNeg = invOneSubX2 := by
  have h : u * uNeg = E ^ 2 - O ^ 2 := by dsimp [u, uNeg]; ring
  rw [h, E_sq]; ring

private lemma u_inv_eq : u⁻¹ = (1 - X ^ 2) * uNeg := by
  have hmul : u * ((1 - X ^ 2) * uNeg) = 1 := by
    calc u * ((1 - X ^ 2) * uNeg)
        = (1 - X ^ 2) * (u * uNeg) := by ring
      _ = (1 - X ^ 2) * invOneSubX2 := by rw [u_mul_uNeg]
      _ = 1 := invOneSubX2_mul
  calc u⁻¹ = u⁻¹ * 1 := (mul_one _).symm
    _ = u⁻¹ * (u * ((1 - X ^ 2) * uNeg)) := by rw [hmul]
    _ = (u⁻¹ * u) * ((1 - X ^ 2) * uNeg) := by ring
    _ = (1 - X ^ 2) * uNeg := by rw [mul_inv_cancel_of_cc constantCoeff_u, one_mul]

private lemma uNeg_inv_eq : uNeg⁻¹ = (1 - X ^ 2) * u := by
  have hmul : uNeg * ((1 - X ^ 2) * u) = 1 := by
    calc uNeg * ((1 - X ^ 2) * u)
        = (1 - X ^ 2) * (u * uNeg) := by ring
      _ = (1 - X ^ 2) * invOneSubX2 := by rw [u_mul_uNeg]
      _ = 1 := invOneSubX2_mul
  calc uNeg⁻¹ = uNeg⁻¹ * 1 := (mul_one _).symm
    _ = uNeg⁻¹ * (uNeg * ((1 - X ^ 2) * u)) := by rw [hmul]
    _ = (uNeg⁻¹ * uNeg) * ((1 - X ^ 2) * u) := by ring
    _ = (1 - X ^ 2) * u := by rw [mul_inv_cancel_of_cc constantCoeff_uNeg, one_mul]

private noncomputable def W : PowerSeries ℚ := u ^ 3

private lemma constantCoeff_W : constantCoeff W = 1 := by
  simp [W, constantCoeff_u]

private noncomputable def L : PowerSeries ℚ := 1 + X * derivative ℚ W * W⁻¹

private lemma L_eq : L = 1 + 3 * X * derivative ℚ u * u⁻¹ := by
  have hW_inv : W⁻¹ = u⁻¹ ^ 3 := by
    have hmul : W * u⁻¹ ^ 3 = 1 := by
      dsimp [W]; rw [← mul_pow, inv_mul_cancel_of_cc constantCoeff_u, one_pow]
    calc W⁻¹ = W⁻¹ * 1 := (mul_one _).symm
      _ = W⁻¹ * (W * u⁻¹ ^ 3) := by rw [hmul]
      _ = (W⁻¹ * W) * u⁻¹ ^ 3 := by ring
      _ = u⁻¹ ^ 3 := by rw [mul_inv_cancel_of_cc constantCoeff_W, one_mul]
  have hdW : derivative ℚ W = 3 * u ^ 2 * derivative ℚ u := by
    simpa [W] using PowerSeries.derivative_pow u 3
  have hu2 : u ^ 2 * u⁻¹ ^ 3 = u⁻¹ := by
    have h1 : u * u⁻¹ = 1 := inv_mul_cancel_of_cc constantCoeff_u
    calc u ^ 2 * u⁻¹ ^ 3 = (u * u⁻¹) ^ 2 * u⁻¹ := by ring
      _ = u⁻¹ := by rw [h1]; ring
  dsimp only [L]
  rw [hdW, hW_inv]
  calc 1 + X * (3 * u ^ 2 * derivative ℚ u) * u⁻¹ ^ 3
      = 1 + 3 * X * derivative ℚ u * (u ^ 2 * u⁻¹ ^ 3) := by ring
    _ = 1 + 3 * X * derivative ℚ u * u⁻¹ := by rw [hu2]

private lemma coeff_even_L (n : ℕ) (hn : 1 ≤ n) : coeff (2 * n) L = 3 := by
  -- Use logarithmic derivative of u * uNeg = invOneSubX2:
  -- u' * u⁻¹ + uNeg' * uNeg⁻¹ = 2 * X * invOneSubX2
  have hder_inv : derivative ℚ invOneSubX2 = 2 * X * invOneSubX2 ^ 2 := by
    have h := congrArg (derivative ℚ) invOneSubX2_mul
    rw [derivative_mul', Derivation.map_one_eq_zero, map_sub, Derivation.map_one_eq_zero,
        PowerSeries.derivative_pow X 2, PowerSeries.derivative_X, mul_one, pow_one] at h
    have h1 : (1 - X ^ 2) * derivative ℚ invOneSubX2 = 2 * X * invOneSubX2 := by
      have : -(2 * X) * invOneSubX2 + (1 - X ^ 2) * derivative ℚ invOneSubX2 = 0 := by
        simpa using h
      linear_combination this
    calc derivative ℚ invOneSubX2
        = (invOneSubX2 * (1 - X ^ 2)) * derivative ℚ invOneSubX2 := by
            rw [mul_comm invOneSubX2 (1 - X ^ 2), invOneSubX2_mul, one_mul]
      _ = invOneSubX2 * ((1 - X ^ 2) * derivative ℚ invOneSubX2) := by ring
      _ = invOneSubX2 * (2 * X * invOneSubX2) := by rw [h1]
      _ = 2 * X * invOneSubX2 ^ 2 := by ring
  have hlog : derivative ℚ u * u⁻¹ + derivative ℚ uNeg * uNeg⁻¹ = 2 * X * invOneSubX2 := by
    have h := congrArg (derivative ℚ) u_mul_uNeg
    rw [derivative_mul', hder_inv] at h
    have h1 := congrArg (· * (u⁻¹ * uNeg⁻¹)) h
    have hu1 := inv_mul_cancel_of_cc constantCoeff_u
    have hu2 := inv_mul_cancel_of_cc constantCoeff_uNeg
    have h3 : invOneSubX2 * (u⁻¹ * uNeg⁻¹) = 1 := by
      rw [← u_mul_uNeg]; linear_combination (u * u⁻¹) * hu2 + hu1
    calc derivative ℚ u * u⁻¹ + derivative ℚ uNeg * uNeg⁻¹
        = (derivative ℚ u * uNeg + u * derivative ℚ uNeg) * (u⁻¹ * uNeg⁻¹) := by
            linear_combination -(derivative ℚ u * u⁻¹) * hu2 - (derivative ℚ uNeg * uNeg⁻¹) * hu1
      _ = 2 * X * invOneSubX2 ^ 2 * (u⁻¹ * uNeg⁻¹) := h1
      _ = 2 * X * invOneSubX2 * (invOneSubX2 * (u⁻¹ * uNeg⁻¹)) := by ring
      _ = 2 * X * invOneSubX2 := by rw [h3, mul_one]
  -- Now compare coeff (2n) of L = 1 + 3 X u' u⁻¹ with 1 + 3 X uNeg' uNeg⁻¹: they are equal!
  -- Because u' * u⁻¹ = (E' + O') * (1 - X^2) * (E - O) and uNeg' * uNeg⁻¹ = (E' - O') * (1 - X^2) * (E + O)
  -- whose difference is 2 * (1 - X^2) * (O' * E - E' * O), which is EVEN!
  -- Multiply by X => ODD! So coeff (2n) of their difference is 0!
  have hdiff_odd : coeff (2 * n) (3 * X * derivative ℚ u * u⁻¹ - 3 * X * derivative ℚ uNeg * uNeg⁻¹) = 0 := by
    have hrew : 3 * X * derivative ℚ u * u⁻¹ - 3 * X * derivative ℚ uNeg * uNeg⁻¹ =
        6 * X * (1 - X ^ 2) * (derivative ℚ O * E - derivative ℚ E * O) := by
      rw [u_inv_eq, uNeg_inv_eq]
      have hdu : derivative ℚ u = derivative ℚ E + derivative ℚ O := map_add _ _ _
      have hdun : derivative ℚ uNeg = derivative ℚ E - derivative ℚ O := map_sub _ _ _
      rw [hdu, hdun]; dsimp [u, uNeg]; ring
    rw [hrew]
    -- Show coeff (2m + 1) of (derivative ℚ O * E - derivative ℚ E * O) is 0 (it's an even series)
    have hO'_odd : ∀ k : ℕ, coeff (2 * k + 1) (derivative ℚ O) = 0 := by
      intro k; rw [PowerSeries.coeff_derivative, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        O_even (k + 1), zero_mul]
    have hE'_even : ∀ k : ℕ, coeff (2 * k) (derivative ℚ E) = 0 := by
      intro k; rw [PowerSeries.coeff_derivative, E_odd k, zero_mul]
    have heven_diff : ∀ k : ℕ, coeff (2 * k + 1) (derivative ℚ O * E - derivative ℚ E * O) = 0 := by
      intro k
      rw [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      have hs1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (2 * k + 1), coeff x.1 (derivative ℚ O) * coeff x.2 E = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        rcases Nat.even_or_odd x.1 with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [show x.2 = 2 * (k - r) + 1 by omega, E_odd (k - r), mul_zero]
        · rw [show x.1 = 2 * r + 1 by omega, hO'_odd r, zero_mul]
      have hs2 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (2 * k + 1), coeff x.1 (derivative ℚ E) * coeff x.2 O = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        rcases Nat.even_or_odd x.1 with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [show x.1 = 2 * r by omega, hE'_even r, zero_mul]
        · rw [show x.2 = 2 * (k - r) by omega, O_even (k - r), mul_zero]
      rw [hs1, hs2, sub_self]
    have hmul_eq : 6 * X * (1 - X ^ 2) * (derivative ℚ O * E - derivative ℚ E * O) =
        C 6 * (X * (derivative ℚ O * E - derivative ℚ E * O) -
          X ^ 3 * (derivative ℚ O * E - derivative ℚ E * O)) := by
      simp only [map_ofNat]; ring
    rw [hmul_eq, PowerSeries.coeff_C_mul, map_sub,
        show 2 * n = (2 * n - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
        show (2 * n - 1) + 1 = 2 * n by omega, coeff_X_pow_mul']
    have h1 : coeff (2 * n - 1) (derivative ℚ O * E - derivative ℚ E * O) = 0 := by
      rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega]; exact heven_diff (n - 1)
    rw [h1]
    by_cases h3 : 3 ≤ 2 * n
    · rw [if_pos h3, show 2 * n - 3 = 2 * (n - 2) + 1 by omega, heven_diff (n - 2)]; ring
    · rw [if_neg h3]; ring
  have hsum_L : coeff (2 * n) (3 * X * derivative ℚ u * u⁻¹ + 3 * X * derivative ℚ uNeg * uNeg⁻¹) = 6 := by
    have hcomb : 3 * X * derivative ℚ u * u⁻¹ + 3 * X * derivative ℚ uNeg * uNeg⁻¹ =
        C 6 * (X ^ 2 * invOneSubX2) := by
      calc 3 * X * derivative ℚ u * u⁻¹ + 3 * X * derivative ℚ uNeg * uNeg⁻¹
          = 3 * X * (derivative ℚ u * u⁻¹ + derivative ℚ uNeg * uNeg⁻¹) := by ring
        _ = 3 * X * (2 * X * invOneSubX2) := by rw [hlog]
        _ = C 6 * (X ^ 2 * invOneSubX2) := by simp only [map_ofNat]; ring
    rw [hcomb, PowerSeries.coeff_C_mul, coeff_X_pow_mul', if_pos (by omega : 2 ≤ 2 * n)]
    simp [invOneSubX2, show (2 * n - 2) % 2 = 0 by omega]
  rw [L_eq, map_add, PowerSeries.coeff_one, if_neg (by omega : ¬ 2 * n = 0), zero_add]
  rw [map_sub] at hdiff_odd
  rw [map_add] at hsum_L
  linarith

private lemma coeff_odd_diff_L (n : ℕ) (hn : 1 ≤ n) :
    coeff (2 * n + 1) ((u - u⁻¹) * L) = 0 := by
  -- (u - u⁻¹) * L = (u - u⁻¹) + 3 * X * derivative ℚ (u + u⁻¹)
  have hident : (u - u⁻¹) * L = (u - u⁻¹) + 3 * X * derivative ℚ (u + u⁻¹) := by
    rw [L_eq, map_add, derivative_inv_of_cc constantCoeff_u]
    have hu1 := inv_mul_cancel_of_cc constantCoeff_u
    calc (u - u⁻¹) * (1 + 3 * X * derivative ℚ u * u⁻¹)
        = (u - u⁻¹) + 3 * X * derivative ℚ u * (u * u⁻¹ - u⁻¹ ^ 2) := by ring
      _ = (u - u⁻¹) + 3 * X * derivative ℚ u * (1 - u⁻¹ ^ 2) := by rw [hu1]
      _ = (u - u⁻¹) + 3 * X * (derivative ℚ u + -derivative ℚ u * u⁻¹ ^ 2) := by ring
  have hsub_u : u - u⁻¹ = X ^ 2 * E + (2 - X ^ 2) * O := by
    rw [u_inv_eq]; dsimp [u, uNeg]; ring
  have hadd_u : u + u⁻¹ = (2 - X ^ 2) * E + X ^ 2 * O := by
    rw [u_inv_eq]; dsimp [u, uNeg]; ring
  have hder_add : derivative ℚ (u + u⁻¹) =
      derivative ℚ ((2 - X ^ 2) * E) + (2 * X * O + X ^ 2 * derivative ℚ O) := by
    rw [hadd_u, map_add, derivative_mul' (X ^ 2) O, PowerSeries.derivative_pow X 2,
        PowerSeries.derivative_X, mul_one, pow_one]
    ring
  have htotal : (u - u⁻¹) * L =
      (X ^ 2 * E + 3 * X * derivative ℚ ((2 - X ^ 2) * E)) +
      (2 * O + 5 * X ^ 2 * O + 3 * X ^ 3 * derivative ℚ O) := by
    rw [hident, hsub_u, hder_add]; ring
  rw [htotal, O_ode, map_add, PowerSeries.coeff_X, if_neg (by omega : ¬ 2 * n + 1 = 1), add_zero]
  -- Show X^2 * E + 3 * X * derivative ((2 - X^2) * E) is an even series (coeff (2n+1) = 0)!
  rw [map_add, coeff_X_pow_mul', if_pos (by omega : 2 ≤ 2 * n + 1),
      show 2 * n + 1 - 2 = 2 * (n - 1) + 1 by omega, E_odd (n - 1), zero_add]
  rw [show 3 * X * derivative ℚ ((2 - X ^ 2) * E) = C 3 * (X * derivative ℚ ((2 - X ^ 2) * E)) by
        rw [map_ofNat, mul_assoc],
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
  have hodd_prod : coeff (2 * n + 1) ((2 - X ^ 2) * E) = 0 := by
    rw [sub_mul, show (2 : PowerSeries ℚ) * E = C 2 * E by rw [map_ofNat], map_sub,
        PowerSeries.coeff_C_mul, coeff_X_pow_mul', if_pos (by omega : 2 ≤ 2 * n + 1),
        show 2 * n + 1 - 2 = 2 * (n - 1) + 1 by omega, E_odd n, E_odd (n - 1)]
    ring
  rw [hodd_prod]; ring

private lemma coeff_odd_u_L (n : ℕ) (hn : 1 ≤ n) :
    coeff (2 * n + 1) (u * L) =
      (-1) ^ n * (3 * (n : ℚ) + 2) * ∏ k ∈ Finset.Icc 1 n, (3 * (k : ℚ) + 1) := by
  have huL : u * L = u + 3 * X * derivative ℚ u := by
    rw [L_eq]
    have hu1 := inv_mul_cancel_of_cc constantCoeff_u
    calc u * (1 + 3 * X * derivative ℚ u * u⁻¹)
        = u + 3 * X * derivative ℚ u * (u * u⁻¹) := by ring
      _ = u + 3 * X * derivative ℚ u := by rw [hu1, mul_one]
  rw [huL, map_add, show 3 * X * derivative ℚ u = C 3 * (X * derivative ℚ u) by rw [map_ofNat, mul_assoc],
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
  have hu_odd : coeff (2 * n + 1) u = cSeq n := by
    rw [u, map_add, E_odd n, O_odd n, zero_add]
  rw [hu_odd]
  unfold cSeq
  push_cast
  ring

private lemma coeff_one_u_inv_L : coeff 1 (u⁻¹ * L) = 1 := by
  -- u⁻¹ * L = u⁻¹ + 3 * X * derivative u * u⁻¹^2 = u⁻¹ - 3 * X * derivative (u⁻¹)
  have h : u⁻¹ * L = u⁻¹ - 3 * X * derivative ℚ u⁻¹ := by
    rw [L_eq, derivative_inv_of_cc constantCoeff_u]; ring
  rw [h, map_sub, show 3 * X * derivative ℚ u⁻¹ = C 3 * (X * derivative ℚ u⁻¹) by rw [map_ofNat, mul_assoc],
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
  have hc1 : coeff 1 u⁻¹ = -(1 / 2 : ℚ) := by
    rw [u_inv_eq, sub_mul, one_mul, map_sub, coeff_X_pow_mul', if_neg (by omega), sub_zero]
    rw [uNeg, map_sub, E_odd 0, O_odd 0, cSeq_zero]; ring
  rw [hc1]
  norm_num

/-! ### Part 5: Putting Everything Together via `A₀ = (u ^ 2).subst (revPS W)` -/

theorem proof_main : ∀ A : PowerSeries ℚ,
    PowerSeries.constantCoeff A = 1 → PowerSeries.coeff 1 A = 1 →
    (∀ n : ℕ, 1 ≤ n → PowerSeries.coeff (2 * n) (A ^ (3 * n)) = 3) →
    (∀ n : ℕ, 1 ≤ n →
      PowerSeries.coeff (2 * n + 1) (A ^ (3 * n + 1)) =
        PowerSeries.coeff (2 * n + 1) (A ^ (3 * n + 2))) →
    ∀ n : ℕ, 1 ≤ n →
      PowerSeries.coeff (2 * n + 1) (A ^ (3 * n + 1)) =
        (-1) ^ n * (3 * (n : ℚ) + 2) * ∏ k ∈ Finset.Icc 1 n, (3 * (k : ℚ) + 1) := by
  intro A hA0 hA1 hAe hAo
  let A₀ : PowerSeries ℚ := (u ^ 2).subst (revPS W)
  have hhsW := hasSubst_X_mul W
  have hhsZ := hasSubst_revPS W
  have hA₀_sub : PowerSeries.subst (X * W) A₀ = u ^ 2 := by
    dsimp only [A₀]
    rw [subst_comp_subst' (constantCoeff_revPS W)
          (by rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]) (u ^ 2),
        subst_revPS_left constantCoeff_W, subst_X_self']
  have hW_inv : W⁻¹ = u⁻¹ ^ 3 := by
    have hmul : W * u⁻¹ ^ 3 = 1 := by
      dsimp [W]; rw [← mul_pow, inv_mul_cancel_of_cc constantCoeff_u, one_pow]
    calc W⁻¹ = W⁻¹ * 1 := (mul_one _).symm
      _ = W⁻¹ * (W * u⁻¹ ^ 3) := by rw [hmul]
      _ = (W⁻¹ * W) * u⁻¹ ^ 3 := by ring
      _ = u⁻¹ ^ 3 := by rw [mul_inv_cancel_of_cc constantCoeff_W, one_mul]
  have hu1 := inv_mul_cancel_of_cc constantCoeff_u
  have hA₀0 : constantCoeff A₀ = 1 := by
    have h := lagrange_coeff constantCoeff_W A₀ 0
    rw [coeff_zero_eq_constantCoeff, hA₀_sub, pow_zero, mul_one] at h
    rw [h, map_mul, map_pow, constantCoeff_u, one_pow, one_mul]
    simp [L]
  have hA₀1 : coeff 1 A₀ = 1 := by
    have h := lagrange_coeff constantCoeff_W A₀ 1
    rw [hA₀_sub, pow_one] at h
    have heq : u ^ 2 * (1 + X * derivative ℚ W * W⁻¹) * W⁻¹ = u⁻¹ * L := by
      change u ^ 2 * L * W⁻¹ = u⁻¹ * L
      rw [hW_inv]
      calc u ^ 2 * L * u⁻¹ ^ 3
          = (u * u⁻¹) ^ 2 * u⁻¹ * L := by ring
        _ = u⁻¹ * L := by rw [hu1]; ring
    rw [heq] at h
    rw [h, coeff_one_u_inv_L]
  have hA₀e : ∀ n : ℕ, 1 ≤ n → coeff (2 * n) (A₀ ^ (3 * n)) = 3 := by
    intro n hn
    have h := lagrange_coeff constantCoeff_W (A₀ ^ (3 * n)) (2 * n)
    rw [PowerSeries.subst_pow hhsW, hA₀_sub] at h
    have hcancel : (u ^ 2) ^ (3 * n) * (1 + X * derivative ℚ W * W⁻¹) * W⁻¹ ^ (2 * n) = L := by
      change (u ^ 2) ^ (3 * n) * L * W⁻¹ ^ (2 * n) = L
      rw [hW_inv, ← pow_mul, ← pow_mul, show 2 * (3 * n) = 6 * n by ring, show 3 * (2 * n) = 6 * n by ring]
      calc u ^ (6 * n) * L * u⁻¹ ^ (6 * n)
          = (u * u⁻¹) ^ (6 * n) * L := by rw [mul_pow]; ring
        _ = L := by rw [hu1, one_pow, one_mul]
    rw [hcancel] at h
    rw [h, coeff_even_L n hn]
  have hA₀_val2 : ∀ n : ℕ, 1 ≤ n →
      coeff (2 * n + 1) (A₀ ^ (3 * n + 2)) = coeff (2 * n + 1) (u * L) := by
    intro n _
    have h := lagrange_coeff constantCoeff_W (A₀ ^ (3 * n + 2)) (2 * n + 1)
    rw [PowerSeries.subst_pow hhsW, hA₀_sub] at h
    have hcancel : (u ^ 2) ^ (3 * n + 2) * (1 + X * derivative ℚ W * W⁻¹) * W⁻¹ ^ (2 * n + 1) =
        u * L := by
      change (u ^ 2) ^ (3 * n + 2) * L * W⁻¹ ^ (2 * n + 1) = u * L
      rw [hW_inv, ← pow_mul, ← pow_mul, show 2 * (3 * n + 2) = (6 * n + 3) + 1 by ring,
          show 3 * (2 * n + 1) = 6 * n + 3 by ring, pow_succ]
      calc u ^ (6 * n + 3) * u * L * u⁻¹ ^ (6 * n + 3)
          = (u * u⁻¹) ^ (6 * n + 3) * (u * L) := by rw [mul_pow]; ring
        _ = u * L := by rw [hu1, one_pow, one_mul]
    rw [hcancel] at h
    exact h
  have hA₀_val1 : ∀ n : ℕ, 1 ≤ n →
      coeff (2 * n + 1) (A₀ ^ (3 * n + 1)) = coeff (2 * n + 1) (u⁻¹ * L) := by
    intro n _
    have h := lagrange_coeff constantCoeff_W (A₀ ^ (3 * n + 1)) (2 * n + 1)
    rw [PowerSeries.subst_pow hhsW, hA₀_sub] at h
    have hcancel : (u ^ 2) ^ (3 * n + 1) * (1 + X * derivative ℚ W * W⁻¹) * W⁻¹ ^ (2 * n + 1) =
        u⁻¹ * L := by
      change (u ^ 2) ^ (3 * n + 1) * L * W⁻¹ ^ (2 * n + 1) = u⁻¹ * L
      rw [hW_inv, ← pow_mul, ← pow_mul, show 2 * (3 * n + 1) = 6 * n + 2 by ring,
          show 3 * (2 * n + 1) = (6 * n + 2) + 1 by ring, pow_succ]
      calc u ^ (6 * n + 2) * L * (u⁻¹ ^ (6 * n + 2) * u⁻¹)
          = (u * u⁻¹) ^ (6 * n + 2) * (u⁻¹ * L) := by rw [mul_pow]; ring
        _ = u⁻¹ * L := by rw [hu1, one_pow, one_mul]
    rw [hcancel] at h
    exact h
  have hA₀o : ∀ n : ℕ, 1 ≤ n →
      coeff (2 * n + 1) (A₀ ^ (3 * n + 1)) = coeff (2 * n + 1) (A₀ ^ (3 * n + 2)) := by
    intro n hn
    rw [hA₀_val1 n hn, hA₀_val2 n hn]
    have hdiff := coeff_odd_diff_L n hn
    rw [sub_mul, map_sub] at hdiff
    linarith
  have hEq : A = A₀ := unique_A hA0 hA1 hAe hAo hA₀0 hA₀1 hA₀e hA₀o
  intro n hn
  rw [hEq, hA₀o n hn, hA₀_val2 n hn, coeff_odd_u_L n hn]

end OMA.S_oeis_a377095.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a377095.main :=
  OMA.S_oeis_a377095.Proof.proof_main
