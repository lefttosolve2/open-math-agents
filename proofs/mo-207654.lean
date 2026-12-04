import OMAStatements.S_mo_207654

namespace OMA.X_mo_207654

open OMA.S_mo_207654

theorem rising_succ (r : ℝ) (n : ℕ) : rising r (n + 1) = rising r n * (r + n) := by
  unfold rising; rw [Finset.prod_range_succ]

theorem rising_one (n : ℕ) : rising 1 n = fac n := by
  induction n with
  | zero => simp [rising, fac]
  | succ n ih => rw [rising_succ, ih]; simp [fac, Nat.factorial_succ]; ring

theorem rising_two (n : ℕ) : rising 2 n = fac (n + 1) := by
  induction n with
  | zero => simp [rising, fac]
  | succ n ih =>
    rw [rising_succ, ih]; simp only [fac, Nat.factorial_succ]; push_cast; ring

theorem rising_shift (r : ℝ) (n : ℕ) : r * rising (r + 1) n = rising r (n + 1) := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising_succ, rising_succ r (n + 1), ← ih]; push_cast; ring

theorem rising_nonneg (r : ℝ) (hr : 0 ≤ r) (n : ℕ) : 0 ≤ rising r n :=
  Finset.prod_nonneg (fun j _ => by positivity)

theorem rising_mono (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) (n : ℕ) : rising r n ≤ rising s n :=
  Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => by linarith)

theorem fac_pos (n : ℕ) : 0 < fac n := by unfold fac; exact_mod_cast Nat.factorial_pos n

theorem coeff_succ (r : ℝ) (n : ℕ) :
    coeff r (1 - r) (1 / 2) 1 1 (n + 1) =
      coeff r (1 - r) (1 / 2) 1 1 n * ((r + n) * (1 - r + n) * (1 / 2 + n) / ((n : ℝ) + 1) ^ 3) := by
  unfold coeff
  rw [rising_succ, rising_succ, rising_succ, rising_one, rising_one]
  have h1 : fac (n + 1) = fac n * ((n : ℝ) + 1) := by
    simp only [fac, Nat.factorial_succ]; push_cast; ring
  rw [h1]
  have := fac_pos n
  field_simp

theorem fac_eq (r s : ℝ) (F : ℕ → ℝ) (h0 : F 0 = 1)
    (hs : ∀ n, F (n + 1) = F n * ((r + n) * (1 - r + n) * (1 / 2 + n) * s / ((n : ℝ) + 1) ^ 3)) :
    ∀ n, F n = coeff r (1 - r) (1 / 2) 1 1 n * s ^ n := by
  intro n
  induction n with
  | zero => rw [h0]; simp [coeff, rising, fac]
  | succ n ih =>
    rw [hs, ih, coeff_succ, pow_succ]
    ring

theorem shift_rel (r : ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * coeff r (1 - r) (1 / 2) 1 1 (n + 1) =
      r * (1 - r) * (1 / 2) * coeff (r + 1) (2 - r) (3 / 2) 2 2 n := by
  unfold coeff
  rw [rising_one, rising_two, ← rising_shift r n, ← rising_shift (1 - r) n,
    ← rising_shift (1 / 2) n]
  have e1 : (1 - r) + 1 = 2 - r := by ring
  have e2 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [e1, e2]
  have h1 : fac (n + 1) = fac n * ((n : ℝ) + 1) := by
    simp only [fac, Nat.factorial_succ]; push_cast; ring
  rw [h1]
  have := fac_pos n
  field_simp

theorem gen (r s C A B : ℝ) (F : ℕ → ℝ)
    (hF : ∀ n, F n = coeff r (1 - r) (1 / 2) 1 1 n * s ^ n) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hz : |s / C| < 1) :
    HasSum (fun n : ℕ => F n * (1 / C) ^ n * (A * n + B) / Real.sqrt (-C))
      ((B * hypergeom r (1 - r) (1 / 2) 1 1 (s / C) +
        (A * (s * r * (1 - r) * (1 / 2)) / C) * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 (s / C)) /
          Real.sqrt (-C)) := by
  set z := s / C with hzdef
  have hzn : ‖z‖ < 1 := by rwa [Real.norm_eq_abs]
  have cb : ∀ n, 0 ≤ coeff r (1 - r) (1 / 2) 1 1 n ∧ coeff r (1 - r) (1 / 2) 1 1 n ≤ 1 := by
    intro n
    unfold coeff
    rw [rising_one]
    have hf := fac_pos n
    have a1 := rising_mono r 1 hr0 hr1 n
    have a2 := rising_mono (1 - r) 1 (by linarith) (by linarith) n
    have a3 := rising_mono (1 / 2) 1 (by norm_num) (by norm_num) n
    rw [rising_one] at a1 a2 a3
    have b1 := rising_nonneg r hr0 n
    have b2 := rising_nonneg (1 - r) (by linarith) n
    have b3 := rising_nonneg (1 / 2) (by norm_num) n
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      calc rising r n * rising (1 - r) n * rising (1 / 2) n ≤ fac n * fac n * fac n := by
            gcongr
        _ = _ := by ring
  have cb2 : ∀ n, 0 ≤ coeff (r + 1) (2 - r) (3 / 2) 2 2 n ∧
      coeff (r + 1) (2 - r) (3 / 2) 2 2 n ≤ (n : ℝ) + 1 := by
    intro n
    unfold coeff
    rw [rising_two]
    have h1 : fac (n + 1) = fac n * ((n : ℝ) + 1) := by
      simp only [fac, Nat.factorial_succ]; push_cast; ring
    have hf := fac_pos n
    have a1 := rising_mono (r + 1) 2 (by linarith) (by linarith) n
    have a2 := rising_mono (2 - r) 2 (by linarith) (by linarith) n
    have a3 := rising_mono (3 / 2) 2 (by norm_num) (by norm_num) n
    rw [rising_two] at a1 a2 a3
    have b1 := rising_nonneg (r + 1) (by linarith) n
    have b2 := rising_nonneg (2 - r) (by linarith) n
    have b3 := rising_nonneg (3 / 2) (by norm_num) n
    have hf1 : 0 < fac (n + 1) := fac_pos (n + 1)
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]
      calc rising (r + 1) n * rising (2 - r) n * rising (3 / 2) n
          ≤ fac (n + 1) * fac (n + 1) * fac (n + 1) := by gcongr
        _ = ((n : ℝ) + 1) * (fac (n + 1) * fac (n + 1) * fac n) := by rw [h1]; ring
  have s1 : Summable (fun n => coeff r (1 - r) (1 / 2) 1 1 n * z ^ n) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (abs_nonneg z) hz))
    rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (cb n).1]
    exact mul_le_of_le_one_left (by positivity) (cb n).2
  have s2 : Summable (fun n => coeff (r + 1) (2 - r) (3 / 2) 2 2 n * z ^ n) := by
    have g1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := |z|)
      (by rwa [Real.norm_eq_abs, abs_abs])
    have g0 := summable_geometric_of_lt_one (abs_nonneg z) hz
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (g1.add g0))
    simp only [norm_mul, norm_pow, Real.norm_eq_abs, pow_one]
    rw [abs_of_nonneg (cb2 n).1]
    have := (cb2 n).2
    have hp : 0 ≤ |z| ^ n := by positivity
    nlinarith
  have H1 : HasSum (fun n => coeff r (1 - r) (1 / 2) 1 1 n * z ^ n)
      (hypergeom r (1 - r) (1 / 2) 1 1 z) := s1.hasSum
  have H2 : HasSum (fun n => coeff (r + 1) (2 - r) (3 / 2) 2 2 n * z ^ n)
      (hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) := s2.hasSum
  have H3 : HasSum (fun n : ℕ => (n : ℝ) * (coeff r (1 - r) (1 / 2) 1 1 n * z ^ n))
      (z * (r * (1 - r) * (1 / 2)) * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    have := H2.mul_left (z * (r * (1 - r) * (1 / 2)))
    refine this.congr_fun (fun n => ?_)
    push_cast
    have sr := shift_rel r n
    rw [pow_succ]
    linear_combination (z ^ n * z) * sr
  have H := ((H1.mul_left B).add (H3.mul_left A)).div_const (Real.sqrt (-C))
  have e2 : (B * hypergeom r (1 - r) (1 / 2) 1 1 z +
        (A * (s * r * (1 - r) * (1 / 2)) / C) * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) /
          Real.sqrt (-C) =
      (B * hypergeom r (1 - r) (1 / 2) 1 1 z +
        A * (z * (r * (1 - r) * (1 / 2)) * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z)) /
          Real.sqrt (-C) := by
    rw [hzdef]; ring
  rw [e2]
  refine H.congr_fun (fun n => ?_)
  rw [hF n, hzdef, div_pow]
  ring

theorem k0 : ∀ n, fac (6 * n) / (fac (3 * n) * fac n ^ 3) =
    coeff (1 / 6) (1 - 1 / 6) (1 / 2) 1 1 n * 1728 ^ n := by
  apply fac_eq _ _ (fun n => fac (6 * n) / (fac (3 * n) * fac n ^ 3)) (by simp [fac])
  intro n
  simp only [fac]
  rw [show 6 * (n + 1) = 6 * n + 1 + 1 + 1 + 1 + 1 + 1 by ring,
    show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring]
  simp only [Nat.factorial_succ]
  have a1 : ((6 * n).factorial : ℝ) ≠ 0 := by positivity
  have a2 : ((3 * n).factorial : ℝ) ≠ 0 := by positivity
  have a3 : ((n).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem k1 : ∀ n, fac (4 * n) / fac n ^ 4 =
    coeff (1 / 4) (1 - 1 / 4) (1 / 2) 1 1 n * 256 ^ n := by
  apply fac_eq _ _ (fun n => fac (4 * n) / fac n ^ 4) (by simp [fac])
  intro n
  simp only [fac]
  rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring]
  simp only [Nat.factorial_succ]
  have a1 : ((4 * n).factorial : ℝ) ≠ 0 := by positivity
  have a3 : ((n).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem k2 : ∀ n, fac (2 * n) * fac (3 * n) / fac n ^ 5 =
    coeff (1 / 3) (1 - 1 / 3) (1 / 2) 1 1 n * 108 ^ n := by
  apply fac_eq _ _ (fun n => fac (2 * n) * fac (3 * n) / fac n ^ 5) (by simp [fac])
  intro n
  simp only [fac]
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring]
  simp only [Nat.factorial_succ]
  have a1 : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  have a2 : ((3 * n).factorial : ℝ) ≠ 0 := by positivity
  have a3 : ((n).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem k3 : ∀ n, fac (2 * n) ^ 3 / fac n ^ 6 =
    coeff (1 / 2) (1 - 1 / 2) (1 / 2) 1 1 n * 64 ^ n := by
  apply fac_eq _ _ (fun n => fac (2 * n) ^ 3 / fac n ^ 6) (by simp [fac])
  intro n
  simp only [fac]
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
  simp only [Nat.factorial_succ]
  have a1 : ((2 * n).factorial : ℝ) ≠ 0 := by positivity
  have a3 : ((n).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem X_main :
    ∀ i : Fin 4,
      let r := alpha i
      let z := scale i / C i
      HasSum (fun n : ℕ => factorialRatio i n * (1 / C i)^n *
        (A i * n + B i) / Real.sqrt (-C i))
        ((B i * hypergeom r (1-r) (1/2) 1 1 z +
          (A i * (scale i * r * (1-r) * (1/2)) / C i) *
            hypergeom (r+1) (2-r) (3/2) 2 2 z) / Real.sqrt (-C i)) := by
  intro i
  have key : ∀ n, factorialRatio i n =
      coeff (alpha i) (1 - alpha i) (1 / 2) 1 1 n * scale i ^ n := by
    intro n
    fin_cases i
    · exact k0 n
    · exact k1 n
    · exact k2 n
    · exact k3 n
  have h0 : 0 ≤ alpha i := by fin_cases i <;> simp [alpha] <;> norm_num
  have h1 : alpha i ≤ 1 := by fin_cases i <;> simp [alpha] <;> norm_num
  have hz : |scale i / C i| < 1 := by
    fin_cases i <;> simp [scale, C, abs_div] <;> norm_num
  exact gen (alpha i) (scale i) (C i) (A i) (B i) (factorialRatio i) key h0 h1 hz

end OMA.X_mo_207654

theorem OMA.solution : type_of% @OMA.S_mo_207654.main := OMA.X_mo_207654.X_main
