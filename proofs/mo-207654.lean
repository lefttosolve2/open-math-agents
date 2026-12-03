import OMAStatements.S_mo_207654
import Mathlib

namespace OMA.W246

open OMA.S_mo_207654

lemma hs_of_eq {f g : ℕ → ℝ} {a b : ℝ} (h : HasSum f a) (hf : ∀ n, f n = g n) (ha : a = b) :
    HasSum g b := by
  rw [← funext hf, ← ha]; exact h

lemma fac_succ (m : ℕ) : fac (m + 1) = ((m : ℝ) + 1) * fac m := by
  unfold fac; push_cast [Nat.factorial_succ]; ring

lemma fac_pos (m : ℕ) : 0 < fac m := by
  unfold fac; exact_mod_cast Nat.factorial_pos m

lemma rising_succ (x : ℝ) (m : ℕ) : rising x (m + 1) = rising x m * (x + m) := by
  unfold rising; rw [Finset.prod_range_succ]

lemma rising_succ' (x : ℝ) (m : ℕ) : rising x (m + 1) = x * rising (x + 1) m := by
  unfold rising
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j _ => ?_
    push_cast; ring

lemma rising_pos (x : ℝ) (hx : 0 < x) (m : ℕ) : 0 < rising x m := by
  unfold rising
  exact Finset.prod_pos fun j _ => by positivity

lemma rising_one (m : ℕ) : rising 1 m = fac m := by
  induction m with
  | zero => simp [rising, fac]
  | succ m ih => rw [rising_succ, ih, fac_succ]; ring

lemma rising_le_one (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) (m : ℕ) : rising x m ≤ fac m := by
  rw [← rising_one]
  unfold rising
  exact Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => by linarith)

lemma coeff_nonneg (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    0 ≤ coeff r (1 - r) (1 / 2) 1 1 n := by
  unfold coeff
  have := rising_pos r hr n
  have := rising_pos (1 - r) (by linarith) n
  have := rising_pos (1 / 2) (by norm_num) n
  have := rising_pos 1 one_pos n
  have := fac_pos n
  positivity

lemma coeff_le (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    coeff r (1 - r) (1 / 2) 1 1 n ≤ 1 := by
  unfold coeff
  rw [rising_one, div_le_one (by have := fac_pos n; positivity)]
  have h1 := rising_le_one r hr hr1.le n
  have h2 := rising_le_one (1 - r) (by linarith) (by linarith) n
  have h3 := rising_le_one (1 / 2) (by norm_num) (by norm_num) n
  have p1 := rising_pos r hr n
  have p2 := rising_pos (1 - r) (by linarith) n
  have p3 := rising_pos (1 / 2) (by norm_num) n
  have := fac_pos n
  calc rising r n * rising (1 - r) n * rising (1 / 2) n
      ≤ fac n * fac n * rising (1 / 2) n := by gcongr
    _ ≤ fac n * fac n * fac n := by gcongr

lemma shift (r z : ℝ) (m : ℕ) :
    coeff (r + 1) (2 - r) (3 / 2) 2 2 m * z ^ m * (r * (1 - r) * (1 / 2) * z) =
      ((m : ℝ) + 1) * (coeff r (1 - r) (1 / 2) 1 1 (m + 1) * z ^ (m + 1)) := by
  unfold coeff
  rw [rising_succ' r, rising_succ' (1 - r), rising_succ' (1 / 2), rising_succ' 1, fac_succ,
    show (1 : ℝ) - r + 1 = 2 - r by ring, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    show (1 : ℝ) + 1 = 2 by norm_num]
  have := rising_pos 2 two_pos m
  have := fac_pos m
  field_simp
  ring

lemma gen (r z A B : ℝ) (hr : 0 < r) (hr1 : r < 1) (hz : |z| < 1) (hz0 : z ≠ 0) :
    HasSum (fun n : ℕ => coeff r (1 - r) (1 / 2) 1 1 n * z ^ n * (A * n + B))
      (B * hypergeom r (1 - r) (1 / 2) 1 1 z +
        A * (r * (1 - r) * (1 / 2) * z) * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) := by
  set c : ℕ → ℝ := fun n => coeff r (1 - r) (1 / 2) 1 1 n with hc
  set d : ℕ → ℝ := fun n => coeff (r + 1) (2 - r) (3 / 2) 2 2 n with hd
  set K : ℝ := r * (1 - r) * (1 / 2) * z with hK
  have hK0 : K ≠ 0 := by
    have : 1 - r ≠ 0 := by linarith
    have : r ≠ 0 := hr.ne'
    rw [hK]; positivity
  have hcb : ∀ n, |c n| ≤ 1 := fun n => by
    rw [abs_le]; constructor
    · have := coeff_nonneg r hr hr1 n; simp only [hc]; linarith
    · exact coeff_le r hr hr1 n
  have hS1 : Summable (fun n => c n * z ^ n) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg z) hz) fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |c n| * |z| ^ n ≤ 1 * |z| ^ n := by gcongr; exact hcb n
      _ = |z| ^ n := one_mul _
  have hS2 : Summable (fun n : ℕ => (n : ℝ) * (c n * z ^ n)) := by
    have hg : Summable (fun n : ℕ => (n : ℝ) ^ 1 * |z| ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa using hz)
    refine Summable.of_norm_bounded hg fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, pow_one, Nat.abs_cast]
    calc (n : ℝ) * (|c n| * |z| ^ n) ≤ n * (1 * |z| ^ n) := by gcongr; exact hcb n
      _ = n * |z| ^ n := by ring
  have hdm : ∀ m : ℕ, d m * z ^ m = ((m + 1 : ℕ) : ℝ) * (c (m + 1) * z ^ (m + 1)) / K := by
    intro m
    rw [eq_div_iff hK0]
    push_cast
    exact shift r z m
  have hSd : Summable (fun m => d m * z ^ m) := by
    have := ((summable_nat_add_iff 1).2 hS2).div_const K
    refine this.congr fun m => ?_
    rw [hdm]
  have hH2 : HasSum (fun n : ℕ => (n : ℝ) * (c n * z ^ n)) (K * hypergeom (r + 1) (2 - r) (3 / 2) 2 2 z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine hs_of_eq (hSd.hasSum.mul_left K) (fun m => ?_) rfl
    rw [hdm]
    field_simp
  have hH1 : HasSum (fun n => c n * z ^ n) (hypergeom r (1 - r) (1 / 2) 1 1 z) := hS1.hasSum
  refine hs_of_eq ((hH1.mul_left B).add (hH2.mul_left A)) (fun n => ?_) ?_
  · simp only [hc]; ring
  · ring

lemma gen2 (i : Fin 4)
    (hf : ∀ n, factorialRatio i n = scale i ^ n * coeff (alpha i) (1 - alpha i) (1 / 2) 1 1 n)
    (hr : 0 < alpha i) (hr1 : alpha i < 1) (hz : |scale i / C i| < 1) (hs : scale i ≠ 0)
    (hC : C i ≠ 0) :
    HasSum (fun n : ℕ => factorialRatio i n * (1 / C i) ^ n *
        (A i * n + B i) / Real.sqrt (-C i))
      ((B i * hypergeom (alpha i) (1 - alpha i) (1 / 2) 1 1 (scale i / C i) +
          (A i * (scale i * alpha i * (1 - alpha i) * (1 / 2)) / C i) *
            hypergeom (alpha i + 1) (2 - alpha i) (3 / 2) 2 2 (scale i / C i)) /
        Real.sqrt (-C i)) := by
  have h := (gen (alpha i) (scale i / C i) (A i) (B i) hr hr1 hz
    (div_ne_zero hs hC)).div_const (Real.sqrt (-C i))
  refine hs_of_eq h (fun n => ?_) ?_
  · rw [hf, div_pow, one_div_pow]
    ring
  · congr 1
    field_simp

lemma r0 (n : ℕ) : fac (6 * n) = 1728 ^ n * rising (1 / 6) n * rising (1 - 1 / 6) n *
    rising (1 / 2) n * fac (3 * n) := by
  induction n with
  | zero => simp [fac, rising]
  | succ n ih =>
    rw [show 6 * (n + 1) = 6 * n + 1 + 1 + 1 + 1 + 1 + 1 by ring,
      show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring]
    simp only [fac_succ, rising_succ]
    rw [ih]
    push_cast
    ring

lemma r1 (n : ℕ) : fac (4 * n) = 256 ^ n * rising (1 / 4) n * rising (1 - 1 / 4) n *
    rising (1 / 2) n * fac n := by
  induction n with
  | zero => simp [fac, rising]
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring]
    simp only [fac_succ, rising_succ]
    rw [ih]
    push_cast
    ring

lemma r2 (n : ℕ) : fac (2 * n) * fac (3 * n) = 108 ^ n * rising (1 / 3) n * rising (1 - 1 / 3) n *
    rising (1 / 2) n * fac n ^ 2 := by
  induction n with
  | zero => simp [fac, rising]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring]
    simp only [fac_succ, rising_succ]
    push_cast
    linear_combination ((2 * (n : ℝ) + 1 + 1) * (2 * n + 1) * (3 * n + 1 + 1 + 1) *
      (3 * n + 1 + 1) * (3 * n + 1)) * ih

lemma r3 (n : ℕ) : fac (2 * n) ^ 3 = 64 ^ n * rising (1 / 2) n * rising (1 - 1 / 2) n *
    rising (1 / 2) n * fac n ^ 3 := by
  have h : ∀ n : ℕ, fac (2 * n) = 4 ^ n * rising (1 / 2) n * fac n := by
    intro n
    induction n with
    | zero => simp [fac, rising]
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
      simp only [fac_succ, rising_succ]
      rw [ih]
      push_cast
      ring
  have h64 : (64 : ℝ) ^ n = (4 ^ n) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, h64]
  ring

lemma aux : ∀ i : Fin 4,
      let r := alpha i
      let z := scale i / C i
      HasSum (fun n : ℕ => factorialRatio i n * (1 / C i)^n *
        (A i * n + B i) / Real.sqrt (-C i))
        ((B i * hypergeom r (1-r) (1/2) 1 1 z +
          (A i * (scale i * r * (1-r) * (1/2)) / C i) *
            hypergeom (r+1) (2-r) (3/2) 2 2 z) / Real.sqrt (-C i)) := by
  intro i
  dsimp only
  have hco : ∀ (r : ℝ) (n : ℕ), coeff r (1 - r) (1 / 2) 1 1 n =
      rising r n * rising (1 - r) n * rising (1 / 2) n / fac n ^ 3 := by
    intro r n; unfold coeff; rw [rising_one]; ring
  fin_cases i
  · apply gen2
    · intro n
      have hf := fac_pos n
      have hf3 := fac_pos (3 * n)
      simp only [factorialRatio, scale, alpha, hco]
      simp
      rw [r0]
      field_simp
    all_goals norm_num [alpha, scale, C, abs_div]
  · apply gen2
    · intro n
      have hf := fac_pos n
      simp only [factorialRatio, scale, alpha, hco]
      simp
      rw [r1]
      field_simp
    all_goals norm_num [alpha, scale, C, abs_div]
  · apply gen2
    · intro n
      have hf := fac_pos n
      simp only [factorialRatio, scale, alpha, hco]
      simp
      rw [r2]
      field_simp
    all_goals norm_num [alpha, scale, C, abs_div]
  · apply gen2
    · intro n
      have hf := fac_pos n
      simp only [factorialRatio, scale, alpha, hco]
      simp
      rw [r3]
      field_simp
    all_goals norm_num [alpha, scale, C, abs_div]

end OMA.W246

theorem OMA.solution : type_of% @OMA.S_mo_207654.main := OMA.W246.aux
