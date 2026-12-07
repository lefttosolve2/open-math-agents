import OMAStatements.S_oeis_a292035

namespace OMA.P292035
open OMA.S_oeis_a292035

def u : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 7
  | 3 => 41
  | n + 4 => 7 * u (n + 3) - 7 * u (n + 2) + 7 * u (n + 1) - u n

/-- Bounded trace of the two unit-circle roots. -/
noncomputable def T (b : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => b
  | n + 2 => b * T b (n + 1) - T b n

lemma trace_sq (b : ℝ) (hb : b ^ 2 < 4) (n : ℕ) : T b n ^ 2 ≤ 4 := by
  have inv : T b n ^ 2 - b * T b n * T b (n + 1) + T b (n + 1) ^ 2 = 4 - b ^ 2 := by
    induction n with
    | zero => simp [T]; ring
    | succ n ih => rw [T]; linear_combination ih
  have h : (4 - b ^ 2) * (4 - T b n ^ 2) = (2 * T b (n + 1) - b * T b n) ^ 2 := by
    linear_combination -4 * inv
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sub_pos.mpr hb)).mp (h.trans_ge (sq_nonneg _)))

lemma pow4 (s x : ℝ) (hs : s ^ 2 = 29) (hx : x * ((7 + s) / 2 - x) = 1) (n : ℕ) :
    x ^ (n + 4) = 7 * x ^ (n + 3) - 7 * x ^ (n + 2) + 7 * x ^ (n + 1) - x ^ n := by
  linear_combination (-x ^ n * (x ^ 2 - (7 - s) / 2 * x + 1)) * hx + (x ^ (n + 2) / 4) * hs

lemma closed (s x : ℝ) (hs : s ^ 2 = 29) (hx : x * ((7 + s) / 2 - x) = 1) (n : ℕ) :
    s * (u n : ℝ) = x ^ n + ((7 + s) / 2 - x) ^ n - T ((7 - s) / 2) n := by
  let b := (7 - s) / 2
  let y := (7 + s) / 2 - x
  change s * (u n : ℝ) = x ^ n + y ^ n - T b n
  induction n using u.induct with
  | case1 => norm_num [u, T]
  | case2 => norm_num [u, T, b, y]; ring
  | case3 => norm_num [u, T, b, y]; linear_combination 2 * hx
  | case4 => norm_num [u, T, b, y]; linear_combination 3 * ((7 + s) / 2) * hx - (s / 4) * hs
  | case5 n h₃ h₂ h₁ h₀ =>
    have hy : y * ((7 + s) / 2 - y) = 1 := by dsimp [y]; linear_combination hx
    have tr (k : ℕ) : T b (k + 2) = b * T b (k + 1) - T b k := rfl
    rw [u]
    push_cast
    simp only [Nat.succ_eq_add_one]
    dsimp only [b] at *
    linear_combination 7 * h₃ - 7 * h₂ + 7 * h₁ - h₀ - pow4 s x hs hx n - pow4 s y hs hy n
      + tr (n + 2) - ((7 + s) / 2) * tr (n + 1) + tr n + T ((7 - s) / 2) (n + 2) / 4 * hs

lemma rounded (n : ℕ) : a n = u n := by
  let s := Real.sqrt 29
  let w := Real.sqrt (7 * (7 + s - 2) - 4)
  let x := (7 + s + Real.sqrt 2 * w) / 4
  let y := (7 + s) / 2 - x
  have hs : s ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs5 : 5 < s := by nlinarith
  have hw : w ^ 2 = 7 * (7 + s - 2) - 4 := Real.sq_sqrt (by linarith)
  have hr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx : x * y = 1 := by
    dsimp only [x, y]
    linear_combination hs / 16 - w ^ 2 / 16 * hr - hw / 8
  have hx3 : 3 ≤ x := by
    dsimp only [x]; linarith [mul_nonneg (Real.sqrt_nonneg 2) (show 0 ≤ w from Real.sqrt_nonneg _)]
  have hy : 0 < y := pos_of_mul_pos_right (hx.trans_gt zero_lt_one) (by linarith : 0 ≤ x)
  have hy3 : y ≤ 1 / 3 := by nlinarith [mul_le_mul_of_nonneg_right hx3 hy.le]
  have hT := trace_sq ((7 - s) / 2) (by nlinarith) n
  have h := closed s x hs hx n
  change s * (u n : ℝ) = x ^ n + y ^ n - T ((7 - s) / 2) n at h
  have ha : alpha 7 = x := by norm_num [alpha, x, s, w]
  have hl : lam 7 = 1 / s := by norm_num [lam, s]
  have hT1 : T ((7 - s) / 2) n ≤ 2 := by nlinarith
  have hT2 : -2 ≤ T ((7 - s) / 2) n := by nlinarith
  have hp : 0 < s := by linarith
  rw [a, ha, hl, one_div_mul_eq_div, round_eq_iff, Set.mem_Ico, le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · rcases n with _ | k
    · norm_num [u]; linarith
    · have hyk := mul_le_mul_of_nonneg_right (pow_le_one₀ hy.le (by linarith : y ≤ 1) (n := k)) hy.le
      rw [pow_succ y] at h
      nlinarith
  · nlinarith [pow_pos hy n]

end OMA.P292035

open OMA.S_oeis_a292035 OMA.P292035 in
theorem OMA.solution : type_of% @OMA.S_oeis_a292035.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [rounded]
  rfl
