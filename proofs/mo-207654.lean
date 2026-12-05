import OMAStatements.S_mo_207654

open OMA.S_mo_207654

private lemma fac_step (n : ℕ) : fac (n+1) = fac n * (n+1) := by
  simp [fac, Nat.factorial_succ, mul_comm]

private lemma rising_step (r : ℝ) (n : ℕ) : rising r (n+1) = rising r n * (r+n) := by
  simp [rising, Finset.prod_range_succ]

private lemma rising_shift (r : ℝ) (n : ℕ) : rising r (n+1) = r * rising (r+1) n := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising_step, ih, rising_step]
    push_cast
    ring

private lemma fac_pos (n : ℕ) : 0 < fac n := by
  unfold fac
  exact_mod_cast Nat.factorial_pos n

private lemma rising_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < rising r n := by
  exact Finset.prod_pos fun _ _ => by positivity

private lemma coeff_step {r s t b c : ℝ} (hb : 0 < b) (hc : 0 < c) (n : ℕ) :
    coeff r s t b c (n+1) = coeff r s t b c n *
      ((r+n)*(s+n)*(t+n) / ((b+n)*(c+n)*(n+1))) := by
  simp only [coeff, rising_step, fac_step]
  have hb' := (rising_pos hb n).ne'
  have hc' := (rising_pos hc n).ne'
  have hf := (fac_pos n).ne'
  field_simp

private lemma coeff_bound {r s t b c : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hb : 0 < b) (hc : 0 < c) (h₁ : r ≤ b) (h₂ : s ≤ c) (h₃ : t ≤ 1) (n : ℕ) :
    0 ≤ coeff r s t b c n ∧ coeff r s t b c n ≤ 1 := by
  induction n with
  | zero => simp [coeff, rising, fac]
  | succ n ih =>
    rw [coeff_step hb hc]
    have hn : (0 : ℝ) ≤ n := by positivity
    have hnon : 0 ≤ (r + n) * (s + n) * (t + n) := by positivity
    have hden : 0 < (b + n) * (c + n) * (n + 1) := by positivity
    have hratio : ((r+n)*(s+n)*(t+n) / ((b+n)*(c+n)*(n+1))) ≤ 1 := by
      rw [div_le_one hden]
      exact mul_le_mul (mul_le_mul (by linarith : r + n ≤ b + n)
        (by linarith : s + n ≤ c + n) (by positivity) (by positivity))
        (by linarith : t + n ≤ (n : ℝ) + 1) (by positivity) (by positivity)
    exact ⟨mul_nonneg ih.1 (div_nonneg hnon hden.le),
      mul_le_one₀ ih.2 (div_nonneg hnon hden.le) hratio⟩

private lemma coeff_summable {r s t b c z : ℝ} (hz : |z| < 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hb : 0 < b) (hc : 0 < c) (h₁ : r ≤ b) (h₂ : s ≤ c) (h₃ : t ≤ 1) :
    Summable fun n : ℕ => coeff r s t b c n * z^n := by
  apply (summable_geometric_of_lt_one (abs_nonneg z) hz).of_norm_bounded
  intro n
  obtain ⟨hn, hle⟩ := coeff_bound hr hs ht hb hc h₁ h₂ h₃ n
  rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hn, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) hle

private lemma base_shift (r z : ℝ) (n : ℕ) :
    ((n+1 : ℕ) : ℝ) * (coeff r (1-r) (1/2) 1 1 (n+1) * z^(n+1)) =
      (z * r * (1-r) * (1/2)) * (coeff (r+1) (2-r) (3/2) 2 2 n * z^n) := by
  have hrise : rising 2 n = fac (n+1) := by
    induction n with
    | zero => norm_num [rising, fac]
    | succ n ih =>
      rw [rising_step, ih, fac_step (n+1)]
      push_cast
      ring
  rw [show (2-r : ℝ) = (1-r)+1 by ring, show (3/2 : ℝ) = (1/2)+1 by ring]
  simp only [coeff, rising_shift, hrise, pow_succ]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, hrise, fac_step]
  push_cast
  have hf := (fac_pos n).ne'
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma fac_multiple_step (k n : ℕ) :
    fac (k * (n+1)) = fac (k*n) * ∏ j ∈ Finset.range k, ((k*n : ℕ) + j + 1 : ℝ) := by
  have aux (m t : ℕ) : fac (m+t) = fac m * ∏ j ∈ Finset.range t, (m + j + 1 : ℝ) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.add_succ, fac_step, ih, Finset.prod_range_succ, mul_assoc]
      push_cast
      ring
  rw [Nat.mul_succ]
  exact aux (k*n) k

private lemma factorial_step (i : Fin 4) (n : ℕ) :
    factorialRatio i (n+1) = factorialRatio i n * (scale i *
      ((alpha i+n) * (1-alpha i+n) * (1/2+n) / ((1+n)*(1+n)*(n+1)))) := by
  have f₁ := (fac_pos n).ne'
  have f₂ := (fac_pos (2*n)).ne'
  have f₃ := (fac_pos (3*n)).ne'
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn' : (1 : ℝ) + n ≠ 0 := by positivity
  fin_cases i <;>
    norm_num [factorialRatio, scale, alpha, fac_multiple_step 6 n, fac_multiple_step 4 n,
      fac_multiple_step 3 n, fac_multiple_step 2 n, fac_step n, Finset.prod_range_succ] <;>
    field_simp [f₁, f₂, f₃, hn, hn'] <;> ring

private lemma normalized (i : Fin 4) (n : ℕ) :
    factorialRatio i n = scale i ^ n * coeff (alpha i) (1-alpha i) (1/2) 1 1 n := by
  induction n with
  | zero =>
    fin_cases i <;> norm_num [factorialRatio, fac, coeff, rising]
  | succ n ih =>
    rw [factorial_step, ih, coeff_step (by norm_num) (by norm_num), pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_207654.main := by
  intro i
  dsimp only
  let r := alpha i
  let z := scale i / C i
  have hr : 0 ≤ r := by fin_cases i <;> norm_num [r, alpha]
  have hr' : r ≤ 1 := by fin_cases i <;> norm_num [r, alpha]
  have hz : |z| < 1 := by fin_cases i <;> norm_num [z, scale, C, abs_div, abs_of_nonneg]
  let u (n : ℕ) := coeff r (1-r) (1/2) 1 1 n * z^n
  let v (n : ℕ) := coeff (r+1) (2-r) (3/2) 2 2 n * z^n
  have hu : HasSum u (hypergeom r (1-r) (1/2) 1 1 z) :=
    (coeff_summable hz hr (by linarith) (by norm_num) (by norm_num) (by norm_num)
      hr' (by linarith) (by norm_num)).hasSum
  have hs : Summable (fun n : ℕ => (n : ℝ) * u n) := by
    have hgeo : Summable (fun n : ℕ => (n : ℝ) * |z|^n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (r := |z|) (by simpa [abs_abs] using hz)
    refine hgeo.of_norm_bounded fun n => ?_
    obtain ⟨hn, hle⟩ := coeff_bound hr (by linarith : 0 ≤ 1-r) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1)
      hr' (by linarith : 1-r ≤ 1) (by norm_num : (1/2:ℝ) ≤ 1) n
    change |(n : ℝ) * (coeff r (1-r) (1/2) 1 1 n * z^n)| ≤ (n : ℝ) * |z|^n
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hn, abs_of_nonneg (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hle) (by positivity)
  let q := z * r * (1-r) * (1/2)
  have hq : q ≠ 0 := by fin_cases i <;> norm_num [q, z, r, scale, C, alpha]
  have hv : HasSum v (hypergeom (r+1) (2-r) (3/2) 2 2 z) := by
    apply Summable.hasSum
    apply (summable_mul_left_iff hq).mp
    exact ((summable_nat_add_iff 1).mpr hs).congr (fun n => base_shift r z n)
  have hweighted : HasSum (fun n : ℕ => (n : ℝ) * u n)
      (q * hypergeom (r+1) (2-r) (3/2) 2 2 z) := by
    have eq : (fun n : ℕ => ((n+1 : ℕ) : ℝ) * u (n+1)) = (fun n => q * v n) := by
      funext n
      exact base_shift r z n
    have shifted : HasSum (fun n : ℕ => ((n+1 : ℕ) : ℝ) * u (n+1))
        (q * hypergeom (r+1) (2-r) (3/2) 2 2 z) := by
      rw [eq]
      exact hv.mul_left q
    simpa using (hasSum_nat_add_iff 1 (f := fun n : ℕ => (n : ℝ) * u n)).mp shifted
  have hsum := ((hu.mul_left (B i)).add (hweighted.mul_left (A i))).div_const (Real.sqrt (-C i))
  have terms : (fun n : ℕ => factorialRatio i n * (1 / C i)^n *
      (A i * n + B i) / Real.sqrt (-C i)) =
      (fun n : ℕ => (B i * u n + A i * ((n : ℝ) * u n)) / Real.sqrt (-C i)) := by
    funext n
    dsimp [u]
    rw [normalized, show z = scale i * (1 / C i) by simp [z, div_eq_mul_inv], mul_pow]
    ring
  rw [terms]
  have hc : A i * (scale i * r * (1-r) * (1/2)) / C i = A i * q := by
    dsimp [q, z]
    ring
  rw [show alpha i = r from rfl, hc, mul_assoc (A i)]
  exact hsum
