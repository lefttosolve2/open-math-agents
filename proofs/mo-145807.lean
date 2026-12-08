import OMAStatements.S_mo_145807

open Polynomial

private noncomputable def a : ℝ[X] := C (1 / 2) * (X + 1)
private noncomputable def b : ℝ[X] := C (1 / 2) * (X - 1)

private noncomputable def pair : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | n + 1 =>
    let p := (pair n).1; let q := (pair n).2
    let r := p ^ 2 - q ^ 2; let s := 2 * p * q
    (a * (a * r - C (2 ^ n) * b * s), a * (a * s + C (2 ^ n) * b * r))

private lemma hval (n : ℕ) :
    (pair n).1.eval 1 = 1 ∧ (pair n).2.eval 1 = 0 ∧
    (pair n).2.derivative.eval 1 = n * (2 : ℝ) ^ n / 4 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [pair, derivative_mul, a, b, ih.1, ih.2.1, ih.2.2, pow_succ] <;> ring

private lemma hbound (x : ℝ) (n : ℕ) :
    ((pair n).1.eval x ^ 2 + (pair n).2.eval x ^ 2) * (|a.eval x| + 2 ^ n * |b.eval x|) ^ 4 ≤
      max 1 |x| ^ (4 * 2 ^ n) := by
  induction n with
  | zero =>
    have h8 : |a.eval x| + |b.eval x| = max 1 |x| := by
      simp [a, b]
      rcases abs_cases (x + 1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases (x - 1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases abs_cases x with ⟨h3, _⟩ | ⟨h3, _⟩ <;> simp only [max_def, h3] <;> split_ifs <;> linarith
    simp [pair, h8]
  | succ n ih =>
    set u := |a.eval x|
    set v := (2 : ℝ) ^ n * |b.eval x|
    set q := (pair n).1.eval x ^ 2 + (pair n).2.eval x ^ 2
    have hu : 0 ≤ u := abs_nonneg _
    have hv : 0 ≤ v := by positivity
    have hq : 0 ≤ q := by positivity
    have hq1 : (pair (n + 1)).1.eval x ^ 2 + (pair (n + 1)).2.eval x ^ 2 =
        q ^ 2 * u ^ 2 * (u ^ 2 + v ^ 2) := by
      simp [pair, q, u, v, mul_pow, sq_abs]; ring
    have h5 : u ^ 2 * (u ^ 2 + v ^ 2) * (u + 2 * v) ^ 4 ≤ (u + v) ^ 8 := by
      linarith only [show 0 ≤ 3*u^6*v^2 + 16*u^5*v^3 + 30*u^4*v^4 +
        24*u^3*v^5 + 12*u^2*v^6 + 8*u*v^7 + v^8 by positivity]
    have hstep : ((pair (n + 1)).1.eval x ^ 2 + (pair (n + 1)).2.eval x ^ 2) *
        (u + 2 ^ (n + 1) * |b.eval x|) ^ 4 ≤ (q * (u + v) ^ 4) ^ 2 := by
      rw [hq1, show (2 : ℝ) ^ (n + 1) * |b.eval x| = 2 * v by dsimp [v]; ring,
        show q ^ 2 * u ^ 2 * (u ^ 2 + v ^ 2) * (u + 2 * v) ^ 4 =
          q ^ 2 * (u ^ 2 * (u ^ 2 + v ^ 2) * (u + 2 * v) ^ 4) by ring,
        show (q * (u + v) ^ 4) ^ 2 = q ^ 2 * (u + v) ^ 8 by ring]
      exact mul_le_mul_of_nonneg_left h5 (sq_nonneg q)
    refine hstep.trans ?_
    rw [show 4 * 2 ^ (n + 1) = 4 * 2 ^ n * 2 by ring, pow_mul]
    exact pow_le_pow_left₀ (by positivity) ih 2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145807.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (8 * C)
  have h := hC (2 * 2 ^ n) (a ^ 2 * (pair n).2) fun x => by
    have h1 := mul_le_mul (le_add_of_nonneg_left (sq_nonneg ((pair n).1.eval x)))
      (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (by positivity)) 4)
      (by positivity) (by positivity) |>.trans (hbound x n)
    have hsq : ((a ^ 2 * (pair n).2).eval x) ^ 2 ≤ (max 1 |x| ^ (2 * 2 ^ n)) ^ 2 := by
      have : ((a ^ 2 * (pair n).2).eval x) ^ 2 = (pair n).2.eval x ^ 2 * |a.eval x| ^ 4 := by
        rw [eval_mul, eval_pow, mul_pow,
          show |a.eval x| ^ 4 = (a.eval x ^ 2) ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]]; ring
      rw [this, ← pow_mul, show 2 * 2 ^ n * 2 = 4 * 2 ^ n by ring]; exact h1
    have h5 : |(a ^ 2 * (pair n).2).eval x| ≤ max 1 |x| ^ (2 * 2 ^ n) :=
      abs_le_of_sq_le_sq hsq (by positivity)
    rcases le_total |x| 1 with hx | hx
    · simpa [max_eq_left hx] using h5.trans (le_max_left _ _)
    · simpa [max_eq_right hx] using h5.trans (le_max_right _ _)
  have hd : (a ^ 2 * (pair n).2).derivative.eval 1 = n * (2 : ℝ) ^ n / 4 := by
    norm_num [derivative_mul, (hval n).2.1, (hval n).2.2, a]
  rw [hd, abs_of_nonneg (by positivity)] at h
  push_cast at h
  nlinarith only [h, mul_pos (sub_pos.mpr hn) (by positivity : (0 : ℝ) < 2 ^ n)]
