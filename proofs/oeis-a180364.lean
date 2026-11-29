import OMAStatements.S_oeis_a180364

/-!
# Proof of Sun's monotonicity and limit conjectures for OEIS A180364

Credit: @PrimordialAA

We prove via Zeilberger telescoping identities that the central Delannoy numbers
`D(n) = sum_{k=0}^n C(n,k) C(n+k,k)` satisfy `(n+1) D(n+1) + n D(n-1) = (6n+3) D(n)`
and `2 a(n) = (4n^2 + n - 1) D(n) + (n+1) D(n+1)`. An inductive sandwich
`L * 2n/(2n+1) <= D(n+1)/D(n) <= L * (2n+1)/(2n+2)` for `L = 3 + 2 sqrt 2` then yields
strict monotonicity and limits for both `r(n) = a(n+1)/a(n)` and
`s(n) = a(n+1)^(1/(n+1)) / a(n)^(1/n)`.
-/

namespace OMA.A180364

open OMA.S_oeis_a180364 Filter Topology Real

def F (n k : ℕ) : ℤ := (n.choose k : ℤ) * ((n + k).choose k : ℤ)
def D (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n.choose k * (n + k).choose k
noncomputable def L : ℝ := 3 + 2 * √2
noncomputable def d (n : ℕ) : ℝ := (D (n + 1) : ℝ) / D n
noncomputable def dLo (n : ℕ) : ℝ := L * (2 * n) / (2 * n + 1)
noncomputable def dHi (n : ℕ) : ℝ := L * (2 * n + 1) / (2 * n + 2)
noncomputable def M (n : ℕ) (x : ℝ) : ℝ :=
  ((4 * (n : ℝ) ^ 2 + 15 * n + 13) * x - (n + 1)) / ((n + 1) * x + (4 * n ^ 2 + n - 1))

lemma s2sq : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
lemma s2_gt : (1414 / 1000 : ℝ) < √2 := by
  have h := sqrt_lt_sqrt (by norm_num) (show (1414 / 1000 : ℝ) ^ 2 < 2 by norm_num)
  rwa [sqrt_sq (by norm_num)] at h
lemma s2_lt : √2 < (1415 / 1000 : ℝ) := by
  have h := sqrt_lt_sqrt (by norm_num) (show (2 : ℝ) < (1415 / 1000 : ℝ) ^ 2 by norm_num)
  rwa [sqrt_sq (by norm_num)] at h
lemma L_gt : (582 / 100 : ℝ) < L := by unfold L; linarith [s2_gt]
lemma L_lt : L < (583 / 100 : ℝ) := by unfold L; linarith [s2_lt]
lemma L_pos : (0 : ℝ) < L := by linarith [L_gt]

lemma D_pos (n : ℕ) : (0 : ℝ) < D n := by
  exact_mod_cast Nat.lt_of_lt_of_le (by simp : 0 < n.choose 0 * (n + 0).choose 0)
    (Finset.single_le_sum (f := fun k => n.choose k * (n + k).choose k) (fun _ _ => Nat.zero_le _) (by simp))

lemma a_pos (n : ℕ) : (0 : ℝ) < a n := by
  exact_mod_cast Nat.lt_of_lt_of_le (by simp : 0 < n.choose 0 * (n + 0).choose 0 * (2 * 0 + 1) ^ 2)
    (Finset.single_le_sum (f := fun k => n.choose k * (n + k).choose k * (2 * k + 1) ^ 2) (fun _ _ => Nat.zero_le _) (by simp))

lemma d_pos (n : ℕ) : 0 < d n := div_pos (D_pos (n + 1)) (D_pos n)
lemma r_pos (n : ℕ) : 0 < r n := div_pos (a_pos (n + 1)) (a_pos n)
lemma s_pos (n : ℕ) : 0 < s n := div_pos (rpow_pos_of_pos (a_pos (n + 1)) _) (rpow_pos_of_pos (a_pos n) _)
lemma dLo_pos (n : ℕ) (hn : 1 ≤ n) : 0 < dLo n := by unfold dLo; have := L_pos; positivity
lemma dHi_pos (n : ℕ) : 0 < dHi n := by unfold dHi; have := L_pos; positivity

lemma ch1 (a b : ℕ) : ((b + 1 : ℤ) * a.choose (b + 1)) = ((a : ℤ) - b) * a.choose b := by
  by_cases h : b ≤ a
  · have h2 : ((a.choose (b + 1) * (b + 1) : ℕ) : ℤ) = ((a.choose b * (a - b) : ℕ) : ℤ) :=
      congrArg Nat.cast (Nat.choose_succ_right_eq a b)
    push_cast [Nat.cast_sub h] at h2; linarith
  · simp [Nat.choose_eq_zero_of_lt (by omega : a < b + 1), Nat.choose_eq_zero_of_lt (by omega : a < b)]

lemma ch2 (a b : ℕ) : ((b + 1 : ℤ) * (a + 1).choose (b + 1)) = ((a + 1 : ℤ) * a.choose b) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases b with
    | zero => simp
    | succ k =>
      have h1 := ih (k + 1); have h2 := ih k
      have h0 : (((n + 1).choose (k + 1) : ℕ) : ℤ) = n.choose k + n.choose (k + 1) := by
        rw [Nat.choose_succ_succ]; push_cast; rfl
      rw [Nat.choose_succ_succ (n + 1) (k + 1)]; simp only [Nat.succ_eq_add_one]
      push_cast at h1 h2 ⊢; linear_combination h1 + h2 - ((n : ℤ) + 1) * h0

lemma ch3 (a b : ℕ) : ((a + 1 - b : ℤ) * (a + 1).choose b) = ((a + 1 : ℤ) * a.choose b) := by
  cases b with
  | zero => simp
  | succ k =>
    have h1 := ch2 a k; have h2 := ch1 a k
    simp only [Nat.choose_succ_succ, Nat.cast_add] at h1 ⊢; push_cast at h1 h2 ⊢; linarith

def G1 (n k : ℕ) : ℤ :=
  if k = 0 then 0 else -2 * (2 * (n : ℤ) + 1) * n.choose (k - 1) * (n + k - 1).choose (k - 1)

lemma G1_step (m k : ℕ) :
    ((m + 2 : ℤ) * F (m + 2) k - (6 * (m + 1) + 3) * F (m + 1) k + (m + 1 : ℤ) * F m k) =
      G1 (m + 1) (k + 1) - G1 (m + 1) k := by
  cases k with
  | zero => simp [F, G1]; ring
  | succ j =>
    unfold F G1; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := ch1 (m + 1) j; have h2 := ch2 (m + 1) j; have h3 := ch3 m (j + 1)
    have h4 := ch2 (m + 1 + j) j; have h5 := ch3 (m + 2 + j) (j + 1); have h6 := ch1 (m + 1 + j) j
    rw [show m + 2 + (j + 1) = m + 2 + j + 1 by omega, show m + 1 + (j + 1) = m + 2 + j by omega,
      show m + (j + 1) = m + 1 + j by omega, show m + 2 + j - 1 = m + 1 + j by omega,
      show m + 1 + (j + 1 + 1) - 1 = m + 2 + j by omega]
    rw [show m + 1 + j + 1 = m + 2 + j by omega] at h4
    apply mul_left_cancel₀ (show ((j + 1 : ℤ) ^ 2 * (m + 2)) ≠ 0 by positivity)
    push_cast at h1 h2 h3 h4 h5 h6 ⊢
    set c1 : ℤ := ((m + 1).choose (j + 1) : ℤ); set c2 : ℤ := ((m + 2).choose (j + 1) : ℤ)
    set d0 : ℤ := ((m + 1 + j).choose j : ℤ); set d1 : ℤ := ((m + 1 + j).choose (j + 1) : ℤ)
    set p : ℤ := m + 2; set q : ℤ := j + 1
    linear_combination p * q ^ 2 * c2 * h5 + p * (p + q) * (q * c2) * h4 + p * (p + q) * (p + j) * d0 * h2 -
      (2 * p - 1) * p * (q * c1) * h4 - (2 * p - 1) * p * (p + j) * d0 * h1 - p * q ^ 2 * d1 * h3 +
      p * (m - j) * (q * c1) * h6 + p * (m - j) * (m + 1) * d0 * h1

lemma sum_F (t N : ℕ) (hN : t + 1 ≤ N) : ∑ k ∈ Finset.range N, F t k = (D t : ℤ) := by
  unfold D F; push_cast; symm
  exact Finset.sum_subset (Finset.range_mono hN) fun k _ hk => by
    simp [Nat.choose_eq_zero_of_lt (not_lt.mp (Finset.mem_range.not.mp hk))]

lemma D_rec (n : ℕ) (hn : 1 ≤ n) : ((n + 1 : ℤ) * D (n + 1)) + (n : ℤ) * D (n - 1) = (6 * n + 3) * D n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsum : ∑ k ∈ Finset.range (m + 3),
      ((m + 2 : ℤ) * F (m + 2) k - (6 * (m + 1) + 3) * F (m + 1) k + (m + 1 : ℤ) * F m k) =
      G1 (m + 1) (m + 3) - G1 (m + 1) 0 := by
    rw [← Finset.sum_range_sub]; exact Finset.sum_congr rfl fun k _ => G1_step m k
  have hG : G1 (m + 1) (m + 3) - G1 (m + 1) 0 = 0 := by simp [G1]
  simp only [hG, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_F (m + 2) (m + 3) (by omega), sum_F (m + 1) (m + 3) (by omega), sum_F m (m + 3) (by omega)] at hsum
  simp only [Nat.add_sub_cancel]; push_cast at hsum ⊢; linarith

def G2 (n k : ℕ) : ℤ :=
  if k = 0 then 0 else -2 * (k : ℤ) * (2 * n + 1 - 2 * k) * n.choose (k - 1) * (n + k).choose k

lemma G2_step (n k : ℕ) :
    (2 * (2 * (k : ℤ) + 1) ^ 2 * F n k - (4 * (n : ℤ) ^ 2 + n - 1) * F n k - (n + 1 : ℤ) * F (n + 1) k) =
      G2 n (k + 1) - G2 n k := by
  cases k with
  | zero => simp [F, G2]; ring
  | succ j =>
    unfold F G2; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := ch1 n j; have h2 := ch2 n j
    have h3 := ch3 (n + j + 1) (j + 1); have h6 := ch2 (n + j + 1) (j + 1)
    rw [show n + (j + 1) = n + j + 1 by omega, show n + 1 + (j + 1) = n + j + 1 + 1 by omega,
      show n + (j + 1 + 1) = n + j + 1 + 1 by omega]
    apply mul_left_cancel₀ (show ((j + 1 : ℤ) * (j + 2) * (n + 1)) ≠ 0 by positivity)
    push_cast at h1 h2 h3 h6 ⊢
    set d1 : ℤ := ((n + j + 1).choose (j + 1) : ℤ); set p : ℤ := n + 1; set q : ℤ := j + 2
    linear_combination (2 * (2 * q - 1) ^ 2 - (4 * n ^ 2 + n - 1)) * q * p * d1 * h1 -
      p * q * ((j + 1) * ((n + 1).choose (j + 1) : ℤ)) * h3 - p * q * (n + q) * d1 * h2 +
      2 * q * (2 * n + 1 - 2 * q) * p * ((j + 1) * (n.choose (j + 1) : ℤ)) * h6 +
      2 * (2 * n + 1 - 2 * q) * p * (n + q) * q * d1 * h1

lemma two_a (n : ℕ) : 2 * (a n : ℤ) = (4 * (n : ℤ) ^ 2 + n - 1) * D n + (n + 1) * D (n + 1) := by
  have hsum : ∑ k ∈ Finset.range (n + 2),
      (2 * (2 * (k : ℤ) + 1) ^ 2 * F n k - (4 * (n : ℤ) ^ 2 + n - 1) * F n k -
        (n + 1 : ℤ) * F (n + 1) k) = G2 n (n + 2) - G2 n 0 := by
    rw [← Finset.sum_range_sub]; exact Finset.sum_congr rfl fun k _ => G2_step n k
  have hG : G2 n (n + 2) - G2 n 0 = 0 := by simp [G2]
  have hA : ∑ k ∈ Finset.range (n + 2), (2 * (2 * (k : ℤ) + 1) ^ 2 * F n k) = 2 * (a n : ℤ) := by
    rw [Finset.sum_range_succ, show F n (n + 1) = 0 by simp [F], mul_zero, add_zero]
    unfold a F; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  simp only [hG, Finset.sum_sub_distrib, ← Finset.mul_sum, hA,
    sum_F n (n + 2) (by omega), sum_F (n + 1) (n + 2) (by omega)] at hsum
  linarith

lemma two_a_succ (n : ℕ) :
    2 * (a (n + 1) : ℤ) = (4 * (n : ℤ) ^ 2 + 15 * n + 13) * D (n + 1) - (n + 1) * D n := by
  have h1 := two_a (n + 1); have h2 := D_rec (n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h2; push_cast at h1 h2 ⊢; linarith

lemma d_bounds (n : ℕ) (hn : 1 ≤ n) : dLo n ≤ d n ∧ d n ≤ dHi n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    change dLo 1 ≤ (D 2 : ℝ) / D 1 ∧ (D 2 : ℝ) / D 1 ≤ dHi 1
    unfold dLo dHi; rw [show D 1 = 3 by decide, show D 2 = 13 by decide]; norm_num
    constructor <;> linarith [L_gt, L_lt]
  | succ k ih =>
    obtain ⟨hlo, hhi⟩ := ih (by omega)
    set t : ℝ := (k : ℝ) + 2; have ht : (2 : ℝ) ≤ t := by simp [t]
    have hL := L_pos
    have hcast2 : ((k + 2 : ℕ) : ℝ) = t := by simp [t]
    have hcast1 : ((k + 1 : ℕ) : ℝ) = t - 1 := by simp [t]; ring
    have hstep : d (k + 2) = (6 * t + 3) / (t + 1) - t / ((t + 1) * d (k + 1)) := by
      have h := D_rec (k + 2) (by omega); rw [show k + 2 - 1 = k + 1 by omega] at h
      have hr : (t + 1) * D (k + 3) + t * D (k + 1) = (6 * t + 3) * D (k + 2) := by
        have hr' : ((k + 2 + 1 : ℝ) * D (k + 3)) + (k + 2 : ℝ) * D (k + 1) = (6 * (k + 2 : ℝ) + 3) * D (k + 2) := by
          exact_mod_cast h
        simpa [t] using hr'
      unfold d; field_simp [ne_of_gt (D_pos (k + 2)), ne_of_gt (D_pos (k + 1)), show (t + 1 : ℝ) ≠ 0 by linarith]
      linarith
    have hanti : ∀ {x y : ℝ}, 0 < x → x ≤ y → t / ((t + 1) * y) ≤ t / ((t + 1) * x) := fun hx hxy =>
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
    have ht1 : (0 : ℝ) < t - 1 := by linarith
    have h2t1 : (0 : ℝ) < 2 * t - 1 := by linarith
    constructor
    · refine le_trans ?_ (show (6 * t + 3) / (t + 1) - t / ((t + 1) * dLo (k + 1)) ≤ d (k + 2) by
        rw [hstep]; linarith [hanti (dLo_pos (k + 1) (by omega)) hlo])
      unfold dLo; rw [hcast2, hcast1, le_sub_iff_add_le, ← sub_nonneg,
        ← mul_nonneg_iff_of_pos_right (show (0 : ℝ) < L * (t + 1) * (2 * t + 1) * (t - 1) by positivity),
        show 2 * (t - 1) + 1 = 2 * t - 1 by ring]
      field_simp [show (t + 1 : ℝ) ≠ 0 by linarith, show (2 * t + 1 : ℝ) ≠ 0 by linarith, ne_of_gt ht1, ne_of_gt hL]
      unfold L; ring_nf; rw [s2sq]; nlinarith [s2_gt]
    · refine le_trans (show d (k + 2) ≤ (6 * t + 3) / (t + 1) - t / ((t + 1) * dHi (k + 1)) by
        rw [hstep]; linarith [hanti (d_pos (k + 1)) hhi]) ?_
      unfold dHi; rw [hcast2, hcast1, ← sub_nonneg,
        ← mul_nonneg_iff_of_pos_right (show (0 : ℝ) < L * (t + 1) * (2 * t + 2) * (2 * t - 1) by positivity),
        show 2 * (t - 1) + 1 = 2 * t - 1 by ring, show 2 * (t - 1) + 2 = 2 * t by ring]
      field_simp [show (t + 1 : ℝ) ≠ 0 by linarith, show (2 * t + 2 : ℝ) ≠ 0 by linarith,
        ne_of_gt h2t1, show (t : ℝ) ≠ 0 by linarith, ne_of_gt hL]
      unfold L; ring_nf; rw [s2sq]; nlinarith [s2_lt]

lemma r_eq_M (n : ℕ) (hn : 1 ≤ n) : r n = M n (d n) := by
  have h0 : 2 * (a n : ℝ) = (4 * (n : ℝ) ^ 2 + n - 1) * D n + (n + 1) * D (n + 1) := by exact_mod_cast two_a n
  have h1 : 2 * (a (n + 1) : ℝ) = (4 * (n : ℝ) ^ 2 + 15 * n + 13) * D (n + 1) - (n + 1) * D n := by
    exact_mod_cast two_a_succ n
  unfold r M d; have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hdp := d_pos n; unfold d at hdp
  rw [div_eq_div_iff (ne_of_gt (a_pos n)) (by nlinarith)]; field_simp [ne_of_gt (D_pos n)]; nlinarith

lemma M_mono (n : ℕ) (hn : 1 ≤ n) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : M n x ≤ M n y := by
  unfold M; have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  have : 0 < (4 * (n : ℝ) ^ 2 + 15 * n + 13) * (4 * n ^ 2 + n - 1) + (n + 1) ^ 2 := by nlinarith
  nlinarith

lemma r_ge (n : ℕ) (hn : 1 ≤ n) : M n (dLo n) ≤ r n := by
  rw [r_eq_M n hn]; exact M_mono n hn (dLo_pos n hn) (d_bounds n hn).1

lemma r_le (n : ℕ) (hn : 1 ≤ n) : r n ≤ M n (dHi n) := by
  rw [r_eq_M n hn]; exact M_mono n hn (d_pos n) (d_bounds n hn).2

lemma M_den (n : ℕ) (hn : 1 ≤ n) (x : ℝ) (hx : 0 < x) :
    0 < ((n : ℝ) + 1) * x + (4 * n ^ 2 + n - 1) := by
  have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; nlinarith

lemma poly_I0 (n : ℕ) (hn : 1 ≤ n) : L < M n (dLo n) := by
  have h1 := M_den n hn (dLo n) (dLo_pos n hn)
  unfold M dLo at h1 ⊢; set t : ℝ := (n : ℝ); have ht : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr hn
  rw [lt_div_iff₀ h1, ← sub_pos, ← mul_pos_iff_of_pos_right (show (0 : ℝ) < 2 * t + 1 by positivity)]
  field_simp [show (2 * t + 1 : ℝ) ≠ 0 by linarith]; unfold L; ring_nf; rw [s2sq]; ring_nf; positivity

lemma poly_I1 (n : ℕ) (hn : 1 ≤ n) : M (n + 1) (dHi (n + 1)) < M n (dLo n) := by
  have h1 := M_den (n + 1) (by omega) (dHi (n + 1)) (dHi_pos (n + 1))
  have h2 := M_den n hn (dLo n) (dLo_pos n hn)
  unfold M dHi at h1; unfold M dLo at h2; unfold M dLo dHi
  set t : ℝ := (n : ℝ); have ht : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr hn
  rw [show ((n + 1 : ℕ) : ℝ) = t + 1 by simp [t]] at h1 ⊢
  rw [div_lt_div_iff₀ h1 h2, ← sub_pos,
    ← mul_pos_iff_of_pos_right (show (0 : ℝ) < (2 * t + 1) * (2 * (t + 1) + 2) by positivity)]
  field_simp [show (2 * t + 1 : ℝ) ≠ 0 by linarith, show (2 * (t + 1) + 2 : ℝ) ≠ 0 by linarith]
  unfold L; ring_nf; rw [s2sq]; ring_nf; positivity

lemma poly_I2 (n : ℕ) (hn : 1 ≤ n) : M n (dHi n) < L * (1 + 3 / (2 * n)) := by
  have h1 := M_den n hn (dHi n) (dHi_pos n)
  unfold M dHi at h1 ⊢; set t : ℝ := (n : ℝ); have ht : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr hn
  rw [div_lt_iff₀ h1, ← sub_pos, ← mul_pos_iff_of_pos_right (show (0 : ℝ) < 2 * t * (2 * t + 2) by positivity)]
  field_simp [show (2 * t + 2 : ℝ) ≠ 0 by linarith, show (2 * t : ℝ) ≠ 0 by linarith]
  unfold L; ring_nf; rw [s2sq]; ring_nf; positivity

lemma poly_I3 (n : ℕ) (hn : 1 ≤ n) :
    M n (dHi n) < M (n + 1) (dLo (n + 1)) * (1 + 2 / ((n : ℝ) * (n + 1))) := by
  have h1 := M_den n hn (dHi n) (dHi_pos n)
  have h2 := M_den (n + 1) (by omega) (dLo (n + 1)) (dLo_pos (n + 1) (by omega))
  unfold M dHi at h1; unfold M dLo at h2; unfold M dHi dLo
  set t : ℝ := (n : ℝ); have ht : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr hn
  rw [show ((n + 1 : ℕ) : ℝ) = t + 1 by simp [t]] at h2 ⊢
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ h1 h2, ← sub_pos,
    ← mul_pos_iff_of_pos_right (show (0 : ℝ) < t * (t + 1) * (2 * t + 2) * (2 * (t + 1) + 1) by positivity)]
  field_simp [show (2 * t + 2 : ℝ) ≠ 0 by linarith, show (2 * (t + 1) + 1 : ℝ) ≠ 0 by linarith,
    show (t * (t + 1) : ℝ) ≠ 0 by positivity]
  unfold L; ring_nf; rw [s2sq]; ring_nf; positivity

lemma r_anti (n : ℕ) : r (n + 1) < r n := by
  cases n with
  | zero =>
    unfold r; rw [show a 0 = 1 by decide, show a 1 = 19 by decide, show a 2 = 205 by decide]; norm_num
  | succ k =>
    exact lt_of_le_of_lt (r_le (k + 2) (by omega)) (lt_of_lt_of_le (poly_I1 (k + 1) (by omega)) (r_ge (k + 1) (by omega)))

lemma tendsto_r : Tendsto r atTop (𝓝 L) := by
  have hi : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hhi : Tendsto (fun n : ℕ => L * (1 + 3 / (2 * (n : ℝ)))) atTop (𝓝 L) := by
    have h := (tendsto_const_nhds (x := L)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (3 / 2 : ℝ))).mul hi))
    simpa [div_eq_mul_inv, mul_zero, add_zero, mul_one, mul_assoc, mul_left_comm, mul_comm] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (by filter_upwards [eventually_ge_atTop 1] with n hn using le_of_lt (lt_of_lt_of_le (poly_I0 n hn) (r_ge n hn)))
    (by filter_upwards [eventually_ge_atTop 1] with n hn using le_of_lt (lt_of_le_of_lt (r_le n hn) (poly_I2 n hn)))

lemma D_lower (n : ℕ) (hn : 1 ≤ n) : (3 / L) * L ^ n / √(2 * n - 1) ≤ D n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp only [zero_add, Nat.cast_one, show D 1 = 3 by decide, pow_one]; norm_num [ne_of_gt L_pos]
  | succ k ih =>
    rw [show (D (k + 2) : ℝ) = d (k + 1) * D (k + 1) by unfold d; field_simp [ne_of_gt (D_pos (k + 1))]]
    refine le_trans ?_ (mul_le_mul (d_bounds (k + 1) (by omega)).1 (ih (by omega))
      (by have := L_pos; positivity) (le_of_lt (d_pos (k + 1))))
    unfold dLo; set t : ℝ := (k : ℝ) + 1; have ht : (1 : ℝ) ≤ t := by simp [t]
    rw [show ((k + 1 : ℕ) : ℝ) = t by simp [t], show ((k + 2 : ℕ) : ℝ) = t + 1 by simp [t]; ring,
      pow_succ, mul_comm (L ^ (k + 1)) L]
    have hs1 : 0 < √(2 * t - 1) := sqrt_pos.mpr (by linarith)
    have hs2 : 0 < √(2 * (t + 1) - 1) := sqrt_pos.mpr (by linarith)
    have hcore : √(2 * t - 1) * (2 * t + 1) ≤ 2 * t * √(2 * (t + 1) - 1) := by
      have : (√(2 * t - 1) * (2 * t + 1)) ^ 2 = (2 * t + 1) ^ 2 * (2 * t - 1) := by rw [mul_pow, sq_sqrt (by linarith)]; ring
      have : (2 * t * √(2 * (t + 1) - 1)) ^ 2 = (2 * t) ^ 2 * (2 * (t + 1) - 1) := by rw [mul_pow, sq_sqrt (by linarith)]
      nlinarith [show 0 ≤ √(2 * t - 1) * (2 * t + 1) by positivity, show 0 ≤ 2 * t * √(2 * (t + 1) - 1) by positivity]
    have hdiv : 1 / √(2 * (t + 1) - 1) ≤ 2 * t / (2 * t + 1) / √(2 * t - 1) := by
      rw [div_le_div_iff₀ hs2 hs1, one_mul, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; exact hcore
    have hmul := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ (3 / L) * L ^ (k + 1) * L by have := L_pos; positivity)
    convert hmul using 1 <;> ring

lemma a_gt_exp (n : ℕ) (hn : 4 ≤ n) : exp (5 / 2 : ℝ) < (a n : ℝ) / L ^ n := by
  have hexp : exp (5 / 2 : ℝ) < 125 / 10 := by
    have h1 : exp 1 < 272 / 100 := by linarith [exp_one_lt_d9]
    have : exp 1 ^ 5 < (272 / 100 : ℝ) ^ 5 := by gcongr
    nlinarith [exp_pos (5 / 2 : ℝ), show exp (5 / 2 : ℝ) ^ 2 = exp 1 ^ 5 by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num,
      show (272 / 100 : ℝ) ^ 5 < (125 / 10 : ℝ) ^ 2 by norm_num]
  refine lt_of_lt_of_le hexp ?_
  rw [le_div_iff₀ (pow_pos L_pos n)]
  by_cases h7 : 7 ≤ n
  · have hr : 2 * (a n : ℝ) = (4 * (n : ℝ) ^ 2 + n - 1) * D n + (n + 1) * D (n + 1) := by exact_mod_cast two_a n
    have hn7 : (7 : ℝ) ≤ n := Nat.cast_le.mpr h7
    have hs : 0 < √(2 * (n : ℝ) - 1) := sqrt_pos.mpr (by linarith)
    have hmain : (125 / 10 : ℝ) * √(2 * (n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by
      have : ((125 / 10 : ℝ) * √(2 * (n : ℝ) - 1)) ^ 2 ≤ ((n : ℝ) ^ 2) ^ 2 := by
        rw [mul_pow, sq_sqrt (by linarith)]
        have h0 : (0 : ℝ) ≤ n - 7 := by linarith
        nlinarith [pow_nonneg h0 3, pow_nonneg h0 4, sq_nonneg ((n : ℝ) - 7),
          show (n : ℝ) ^ 4 - (125 / 10 : ℝ) ^ 2 * (2 * n - 1) =
            (n - 7) ^ 4 + 28 * (n - 7) ^ 3 + 294 * (n - 7) ^ 2 + 1059.5 * (n - 7) + 369.75 by ring]
      nlinarith
    have h3L : (1 : ℝ) < 2 * (3 / L) := by rw [← mul_div_assoc, one_lt_div L_pos]; linarith [L_lt]
    have hD := mul_le_mul_of_nonneg_left (D_lower n (by omega)) (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2)
    have hstep : (125 / 10 : ℝ) * L ^ n ≤ 2 * (n : ℝ) ^ 2 * ((3 / L) * L ^ n / √(2 * (n : ℝ) - 1)) := by
      rw [← mul_div_assoc, le_div_iff₀ hs]
      have : 0 ≤ (n : ℝ) ^ 2 * L ^ n := by have := L_pos; positivity
      nlinarith [pow_pos L_pos n]
    nlinarith [D_pos n, D_pos (n + 1)]
  · have chk : ∀ m v : ℕ, a m = v → (125 / 10 : ℝ) * (583 / 100) ^ m ≤ v → (125 / 10 : ℝ) * L ^ m ≤ a m :=
      fun m v hm hv => by rw [hm]; have := pow_le_pow_left₀ (le_of_lt L_pos) (le_of_lt L_lt) m; linarith
    rcases (show n = 4 ∨ n = 5 ∨ n = 6 by omega) with rfl | rfl | rfl
    · exact chk 4 14961 (by decide) (by norm_num)
    · exact chk 5 114483 (by decide) (by norm_num)
    · exact chk 6 839917 (by decide) (by norm_num)

lemma log_r (n : ℕ) : log (r n) = log (a (n + 1)) - log (a n) :=
  log_div (ne_of_gt (a_pos (n + 1))) (ne_of_gt (a_pos n))

lemma log_s (n : ℕ) : log (s n) = log (a (n + 1)) / ((n : ℝ) + 1) - log (a n) / n := by
  unfold s; rw [log_div (ne_of_gt (rpow_pos_of_pos (a_pos (n + 1)) _)) (ne_of_gt (rpow_pos_of_pos (a_pos n) _)),
    log_rpow (a_pos (n + 1)), log_rpow (a_pos n)]; ring

lemma s_mono (n : ℕ) (hn : 1 ≤ n) : s n < s (n + 1) := by
  rw [← log_lt_log_iff (s_pos n) (s_pos (n + 1)), log_s n, log_s (n + 1), show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by simp]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [← mul_lt_mul_iff_right₀ (show (0 : ℝ) < n * (n + 1) * (n + 2) by positivity)]
  rw [show (n : ℝ) * (n + 1) * (n + 2) * (log (a (n + 1)) / (n + 1) - log (a n) / n) =
      n * (n + 2) * log (a (n + 1)) - (n + 1) * (n + 2) * log (a n) by
    field_simp [ne_of_gt hn0, show (n : ℝ) + 1 ≠ 0 by linarith],
    show (n : ℝ) * (n + 1) * (n + 2) * (log (a (n + 2)) / (n + 1 + 1) - log (a (n + 1)) / (n + 1)) =
      n * (n + 1) * log (a (n + 2)) - n * (n + 2) * log (a (n + 1)) by
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
    field_simp [show (n : ℝ) + 1 ≠ 0 by linarith, show (n : ℝ) + 2 ≠ 0 by linarith]]
  by_cases h4 : 4 ≤ n
  · have h1 : log (r n) < log L + 3 / (2 * n) := by
      have hdiv : r n / L < 1 + 3 / (2 * n) := by rw [div_lt_iff₀ L_pos]; linarith [lt_of_le_of_lt (r_le n hn) (poly_I2 n hn)]
      have hlog := log_le_sub_one_of_pos (div_pos (r_pos n) L_pos)
      rw [log_div (ne_of_gt (r_pos n)) (ne_of_gt L_pos)] at hlog; linarith
    have h2 : log (r n / r (n + 1)) < 2 / ((n : ℝ) * (n + 1)) := by
      have hrr : r n / r (n + 1) < 1 + 2 / ((n : ℝ) * (n + 1)) := by
        rw [div_lt_iff₀ (r_pos (n + 1))]; have : (0 : ℝ) < 1 + 2 / ((n : ℝ) * (n + 1)) := by positivity
        nlinarith [poly_I3 n hn, r_le n hn, r_ge (n + 1) (by omega)]
      linarith [log_le_sub_one_of_pos (div_pos (r_pos n) (r_pos (n + 1)))]
    have h3 : (n : ℝ) * log L + 5 / 2 < log (a n) := by
      have hlog := log_lt_log (exp_pos _) (a_gt_exp n h4)
      rw [log_exp, log_div (ne_of_gt (a_pos n)) (ne_of_gt (pow_pos L_pos n)), log_pow] at hlog; linarith
    have hm1 : (n : ℝ) * log (r n) < n * log L + 3 / 2 := by
      linarith [mul_lt_mul_of_pos_left h1 hn0, show (n : ℝ) * (log L + 3 / (2 * n)) = n * log L + 3 / 2 by field_simp [ne_of_gt hn0]]
    have hm2 : ((n : ℝ) * (n + 1) / 2) * log (r n / r (n + 1)) < 1 := by
      linarith [mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < n * (n + 1) / 2),
        show ((n : ℝ) * (n + 1) / 2) * (2 / (n * (n + 1))) = 1 by field_simp [show (n : ℝ) * (n + 1) ≠ 0 by positivity]]
    rw [log_r n] at hm1; rw [log_div (ne_of_gt (r_pos n)) (ne_of_gt (r_pos (n + 1))), log_r n, log_r (n + 1)] at hm2; linarith
  · have hpow : a (n + 1) ^ (2 * n * (n + 2)) < a n ^ ((n + 1) * (n + 2)) * a (n + 2) ^ (n * (n + 1)) := by
      rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
      · rw [show a 1 = 19 by decide, show a 2 = 205 by decide, show a 3 = 1839 by decide]; norm_num
      · rw [show a 2 = 205 by decide, show a 3 = 1839 by decide, show a 4 = 14961 by decide]; norm_num
      · rw [show a 3 = 1839 by decide, show a 4 = 14961 by decide, show a 5 = 114483 by decide]; norm_num
    have hlog := log_lt_log (pow_pos (a_pos (n + 1)) _) (show ((a (n + 1) : ℝ) ^ (2 * n * (n + 2))) <
      ((a n : ℝ) ^ ((n + 1) * (n + 2))) * ((a (n + 2) : ℝ) ^ (n * (n + 1))) by exact_mod_cast hpow)
    rw [log_pow, log_mul (ne_of_gt (pow_pos (a_pos n) _)) (ne_of_gt (pow_pos (a_pos (n + 2)) _)), log_pow, log_pow] at hlog
    push_cast at hlog; linarith

lemma tendsto_s : Tendsto s atTop (𝓝 1) := by
  have hr_anti : Antitone r := antitone_nat_of_succ_le fun n => le_of_lt (r_anti n)
  have ha_b : ∀ n : ℕ, r n ^ n ≤ a n ∧ (a n : ℝ) ≤ r 0 ^ n := fun n => by
    induction n with
    | zero =>
      have h0 : a 0 = 1 := by decide
      rw [h0]; simp
    | succ k ih =>
      rw [show (a (k + 1) : ℝ) = r k * a k by unfold r; field_simp [ne_of_gt (a_pos k)], pow_succ, pow_succ]
      exact ⟨le_trans (mul_le_mul (pow_le_pow_left₀ (le_of_lt (r_pos _)) (hr_anti (Nat.le_succ k)) k)
        (hr_anti (Nat.le_succ k)) (le_of_lt (r_pos _)) (pow_nonneg (le_of_lt (r_pos _)) k))
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ih.1 (le_of_lt (r_pos k))),
        by rw [mul_comm (r 0 ^ k)]; exact mul_le_mul (hr_anti (Nat.zero_le k)) ih.2 (le_of_lt (a_pos k)) (le_of_lt (r_pos 0))⟩
  have hls : ∀ n : ℕ, 1 ≤ n → log (s n) = (n * log (r n) - log (a n)) / ((n : ℝ) * (n + 1)) := fun n hn => by
    rw [log_s n, log_r n]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0), show (n : ℝ) + 1 ≠ 0 by positivity]; ring
  have hlo : Tendsto (fun n : ℕ => (log L - log (r 0)) / (n : ℝ)) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    simpa [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := log L - log (r 0))).mul hi
  have hdiff : Tendsto (fun n : ℕ => log (s n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [hls n hn]
      have hLle := log_le_log L_pos (le_of_lt (lt_of_lt_of_le (poly_I0 n hn) (r_ge n hn)))
      have hale : log (a n) ≤ n * log (r 0) := by simpa [log_pow] using log_le_log (a_pos n) (ha_b n).2
      have hneg : log L - log (r 0) ≤ 0 := by linarith [log_le_log L_pos (le_trans (le_of_lt (lt_of_lt_of_le (poly_I0 1 le_rfl) (r_ge 1 le_rfl))) (hr_anti (by omega : 0 ≤ 1)))]
      have hstep1 : (log L - log (r 0)) / (n : ℝ) ≤ (n * (log L - log (r 0))) / ((n : ℝ) * (n + 1)) := by
        rw [div_le_div_iff₀ hn0 (by positivity)]; nlinarith
      exact le_trans hstep1 (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hls n hn]
      have hge : (n : ℝ) * log (r n) ≤ log (a n) := by simpa [log_pow] using log_le_log (pow_pos (r_pos n) n) (ha_b n).1
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hexp := continuous_exp.continuousAt.tendsto.comp hdiff
  rw [exp_zero] at hexp; exact hexp.congr fun n => exp_log (s_pos n)

end OMA.A180364

theorem OMA.solution : type_of% @OMA.S_oeis_a180364.main :=
  ⟨OMA.A180364.r_anti, OMA.A180364.tendsto_r, OMA.A180364.s_mono, OMA.A180364.tendsto_s⟩
