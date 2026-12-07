import OMAStatements.S_oeis_a380709

open PowerSeries Finset OMA.S_oeis_a380709

namespace P380709

abbrev PS := PowerSeries (ZMod 2)
abbrev φ := Int.castRingHom (ZMod 2)

-- Separate the low binary digits in Lucas's theorem.
theorem luc (n k a b r s : ℕ)
    (ha : n / 2 = a := by omega) (hb : k / 2 = b := by omega)
    (hr : n % 2 = r := by omega) (hs : k % 2 = s := by omega) :
    (n.choose k : ZMod 2) = (r.choose s : ZMod 2) * (a.choose b : ZMod 2) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div (p := 2) (n := n) (k := k)
  rw [← ZMod.intCast_eq_intCast_iff, ha, hb, hr, hs] at h
  exact_mod_cast h

theorem frob (F : PS) : F ^ 2 = expand 2 two_ne_zero F := by
  simpa [expand, MvPowerSeries.map_id] using
    (MvPowerSeries.map_frobenius_expand 2 two_ne_zero (f := F)).symm

theorem split (F E O : PS) (he : ∀ m, coeff (2 * m) F = coeff m E)
    (ho : ∀ m, coeff (2 * m + 1) F = coeff m O) : F = E ^ 2 + X * O ^ 2 := by
  rw [frob, frob]
  ext n
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · cases k with
    | zero => simpa using he 0
    | succ k =>
      rw [map_add, coeff_expand_mul, he, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        coeff_succ_X_mul, coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]
  · simp [coeff_expand_of_not_dvd 2 two_ne_zero E (show ¬2 ∣ 2 * k + 1 by omega),
      coeff_succ_X_mul, ho]

noncomputable def Cs : PS := PowerSeries.mk fun n => ((4 * n - 1).choose n : ZMod 2)
noncomputable def T (d : ℕ) : PS := PowerSeries.mk fun n => ((4 * n + d).choose n : ZMod 2)

theorem Cs_split : Cs = Cs ^ 2 + X * T 1 ^ 2 := by
  apply split
  · rintro (_ | m)
    · simp [Cs]
    · simpa [Cs] using luc (4 * (2 * (m + 1)) - 1) (2 * (m + 1)) (4 * (m + 1) - 1) (m + 1) 1 0
  · intro m
    simpa [Cs, T] using luc (4 * (2 * m + 1) - 1) (2 * m + 1) (4 * m + 1) m 1 1

theorem T_split : T 1 = T 0 ^ 2 + X * T 2 ^ 2 := by
  apply split <;> intro m
  · simpa [T] using luc (4 * (2 * m) + 1) (2 * m) (4 * m) m 1 0
  · simpa [T] using luc (4 * (2 * m + 1) + 1) (2 * m + 1) (4 * m + 2) m 1 1

theorem even_split (d : ℕ) : T (2 * d) = T d ^ 2 := by
  rw [← add_zero (T d ^ 2), ← mul_zero (X : PS), ← zero_pow (by decide : 2 ≠ 0)]
  apply split <;> intro m
  · simpa [T] using luc (4 * (2 * m) + 2 * d) (2 * m) (4 * m + d) m 0 0
  · simpa [T] using luc (4 * (2 * m + 1) + 2 * d) (2 * m + 1) (4 * m + 2 + d) m 0 1

theorem T_const (d : ℕ) : constantCoeff (T d) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply, T]

theorem Ds_eq : T 1 = 1 + X * T 1 ^ 4 := by
  have h := even_split 0
  have hu : IsUnit (T 0) := isUnit_iff_constantCoeff.mpr (by simp [T_const])
  have hz : T 0 * (T 0 - 1) = 0 := by linear_combination -h
  have h0 := sub_eq_zero.mp ((hu.mul_right_eq_zero).mp hz)
  have h1 := T_split
  rw [h0, even_split 1] at h1
  linear_combination h1

theorem Cs_const : constantCoeff Cs = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [Cs]

theorem CD : Cs * T 1 = 1 := by
  have hC := Cs_split
  have hD := Ds_eq
  set P := Cs * T 1 with hP
  have h : (P - 1) * (T 1 - P - 1) = 0 := by
    rw [hP]
    linear_combination T 1 ^ 2 * hC - hD
  have hu : IsUnit (T 1 - P - 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hP]
    simp only [map_sub, map_mul, map_one, Cs_const, T_const]
    decide
  exact sub_eq_zero.mp ((hu.mul_left_eq_zero).mp h)

theorem uniqD (U : PS) (hU : U = 1 + X * U ^ 4) : U = T 1 := by
  have hD := Ds_eq
  have h : (U - T 1) * (1 - X * (U ^ 3 + U ^ 2 * T 1 + U * T 1 ^ 2 + T 1 ^ 3)) = 0 := by
    linear_combination hU - hD
  have hu : IsUnit (1 - X * (U ^ 3 + U ^ 2 * T 1 + U * T 1 ^ 2 + T 1 ^ 3)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  exact sub_eq_zero.mp ((hu.mul_left_eq_zero).mp h)

theorem map_abs (F : PowerSeries ℤ) : map φ (absPS F) = map φ F := by
  ext n
  simp only [coeff_map, absPS, coeff_mk]
  rcases abs_choice (coeff n F) with h | h <;> rw [h]
  simp [ZMod.neg_eq_self_mod_two]

theorem two_eq_zero : (2 : PS) = 0 := by
  rw [← map_ofNat (C (R := ZMod 2)) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 by decide, map_zero]

theorem modA (A : PowerSeries ℤ) (h : IsGF A) : map φ A = Cs := by
  obtain ⟨B, hB, hA⟩ := h
  have h1 : map φ A * map φ B = 1 := by rw [← map_mul, hB, map_one]
  have h2 : map φ A = 1 + X * (map φ B) ^ 3 := by
    conv_lhs => rw [hA]
    rw [map_add, map_mul, map_pow, map_abs, map_one, map_X]
  have h3 : map φ B = 1 + X * (map φ B) ^ 4 := by
    linear_combination (-(map φ B)) * h2 + h1 - X * (map φ B) ^ 4 * two_eq_zero
  have h4 := uniqD _ h3
  rw [h4] at h1
  linear_combination Cs * h1 - (map φ A) * CD

theorem parity (A : PowerSeries ℤ) (h : IsGF A) (n : ℕ) :
    coeff n A ≡ ((4 * n - 1).choose n : ℤ) [ZMOD 2] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
  have hc : ((coeff n A : ℤ) : ZMod 2) = coeff n (map φ A) := by rw [coeff_map]; rfl
  rw [hc, modA A h, Cs, coeff_mk]
  push_cast
  rfl

def b : ℕ → ℤ
  | 0 => 1
  | n + 1 => -∑ i : Fin (n + 1), b i * ∑ j : Fin (n - i + 1), |b j| *
      ∑ l : Fin (n - i - j + 1), |b l| * |b (n - i - j - l)|
decreasing_by all_goals omega

-- Use the same finite convolution for the recursive coefficients and for products.
theorem convolution (F G : PowerSeries ℤ) (n : ℕ) :
    coeff n (F * G) = ∑ i : Fin (n + 1), coeff i F * coeff (n - i) G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun i => coeff i F * coeff (n - i) G)]

theorem D_eq : PowerSeries.mk b = 1 - X * PowerSeries.mk b * (absPS (PowerSeries.mk b)) ^ 3 := by
  ext n
  cases n with
  | zero => simp [b]
  | succ n =>
    rw [coeff_mk, b, map_sub, mul_assoc, coeff_succ_X_mul, coeff_one, if_neg (by omega), zero_sub]
    simp only [pow_succ' _ 2, pow_two, convolution, absPS, coeff_mk]

theorem exists_gf : ∃ A, IsGF A := by
  have hc : constantCoeff (PowerSeries.mk b) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp [b]
  set A := invOfUnit (PowerSeries.mk b) 1 with hAdef
  have hAD : A * PowerSeries.mk b = 1 := by
    rw [mul_comm]; exact mul_invOfUnit (PowerSeries.mk b) 1 (by rw [hc]; rfl)
  refine ⟨A, PowerSeries.mk b, hAD, ?_⟩
  have := congrArg (A * ·) D_eq
  linear_combination -this + (1 + X * (absPS (PowerSeries.mk b)) ^ 3) * hAD

end P380709

theorem OMA.solution : type_of% @OMA.S_oeis_a380709.main :=
  ⟨P380709.exists_gf, fun A h n => P380709.parity A h n⟩
