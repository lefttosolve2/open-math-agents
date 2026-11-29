import OMAStatements.S_oeis_a381362

/-!
OEIS A381362, the registry statement: if `A(0) = 1` and the coefficient identity holds, then every
coefficient of `A` past the constant term is `2` modulo `4`.

The inner series never needs to be unfolded. Write `P = (1 + X) * (A + 1)` and `c r` for the
coefficient `r` of `A + 1`. The identity makes every coefficient of `P` even, so every coefficient of
`P * Q` is even for any `Q`, and the sum in the identity is even. For `r > 0` this gives
`4 ∣ coeff r P = c r + c (r - 1)`. Since `c 0 = 2`, induction gives `c r % 4 = 2` for all `r`, and for
`r > 0` the coefficient `r` of `A` is `c r`.
-/

namespace OMA.A381362Proof

/-- If every coefficient of `P` is even, so is every coefficient of `P * Q`. -/
lemma two_dvd_coeff_mul (P Q : PowerSeries ℤ) (h : ∀ i, (2 : ℤ) ∣ PowerSeries.coeff i P)
    (r : ℕ) : (2 : ℤ) ∣ PowerSeries.coeff r (P * Q) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.dvd_sum (fun x _ => dvd_mul_of_dvd_left (h x.1) _)

/-- A sum of coefficients of multiples of `P` is even when every coefficient of `P` is even. -/
lemma two_dvd_sum_coeff_mul (P : PowerSeries ℤ) (hP : ∀ i, (2 : ℤ) ∣ PowerSeries.coeff i P)
    (F : ℕ → PowerSeries ℤ) (s : Finset ℕ) (r : ℕ) :
    (2 : ℤ) ∣ ∑ n ∈ s, PowerSeries.coeff r (P * F n) :=
  Finset.dvd_sum (fun n _ => two_dvd_coeff_mul P (F n) hP r)

lemma four_dvd_two_mul {x : ℤ} (h : (2 : ℤ) ∣ x) : (4 : ℤ) ∣ 2 * x := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k, by omega⟩

lemma coeff_succ_one_add_X_mul (B : PowerSeries ℤ) (r : ℕ) :
    PowerSeries.coeff (r + 1) ((1 + PowerSeries.X) * B) =
      PowerSeries.coeff (r + 1) B + PowerSeries.coeff r B := by
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul]

end OMA.A381362Proof

open OMA.A381362Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a381362.main := by
  intro A hA h
  have h2 : ∀ i, (2 : ℤ) ∣ PowerSeries.coeff i ((1 + PowerSeries.X) * (A + 1)) := by
    intro i
    rw [h i]
    refine dvd_add ?_ (dvd_mul_right 2 _)
    split
    · exact dvd_refl 2
    · exact dvd_zero 2
  have h4 : ∀ r : ℕ,
      (4 : ℤ) ∣ PowerSeries.coeff (r + 1) (A + 1) + PowerSeries.coeff r (A + 1) := by
    intro r
    rw [← coeff_succ_one_add_X_mul, h (r + 1), if_neg (Nat.add_one_ne_zero r), zero_add]
    exact four_dvd_two_mul (two_dvd_sum_coeff_mul _ h2 _ _ _)
  have h0 : PowerSeries.coeff 0 (A + 1) = 2 := by
    rw [map_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, hA, PowerSeries.coeff_zero_one]
    omega
  have hc : ∀ r : ℕ, PowerSeries.coeff r (A + 1) % 4 = 2 := by
    intro r
    induction r with
    | zero =>
      have := h0
      omega
    | succ r ih =>
      have := h4 r
      omega
  intro r hr
  have := hc r
  rw [map_add, PowerSeries.coeff_one, if_neg hr.ne', add_zero] at this
  exact this
