import OMAStatements.S_oeis_a301483
import Mathlib

/-!
# A301483: Barker's generating function and recurrence

Let `c = 2^(1/3)`, so `1/(c - 1) = 1 + c + c^2`.  Define integers `B` by
`B 0 = 1, B 1 = 3, B 2 = 11, B (n+3) = 3 B (n+2) + 3 B (n+1) + B n - 1`.
The error `w n = (1 + c + c^2) B n - B (n+1) - (c + c^2)/6` satisfies
`w (n+2) = (2 - c - c^2) w (n+1) - (c - 1) w n`, and the quadratic form
`Q n = w (n+1)^2 - (2 - c - c^2) w n w (n+1) + (c - 1) (w n)^2` satisfies `Q (n+1) = (c - 1) Q n`.
This gives `|w n| < (c + c^2)/6 < 1/2` for `n ≥ 1`, hence `⌊B n / (c - 1)⌋ = B (n+1)`,
so `a (n+1) = B n`; the two conjectures follow.
-/

namespace OMA.A301483Proof

open OMA.S_oeis_a301483

noncomputable def c : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

theorem c_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _

theorem c_cube : c ^ 3 = 2 := by
  unfold c
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem c_lo : (1.2599 : ℝ) < c := by
  by_contra h
  have h' : c ≤ 1.2599 := not_lt.1 h
  have : c ^ 3 ≤ (1.2599 : ℝ) ^ 3 := pow_le_pow_left₀ c_pos.le h' 3
  rw [c_cube] at this
  norm_num at this

theorem c_hi : c < 1.26 := by
  by_contra h
  have h' : (1.26 : ℝ) ≤ c := not_lt.1 h
  have : (1.26 : ℝ) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by norm_num) h' 3
  rw [c_cube] at this
  norm_num at this

theorem c_sq_lo : (1.58734801 : ℝ) < c ^ 2 := by
  have := c_lo
  nlinarith

theorem c_sq_hi : c ^ 2 < (1.5876 : ℝ) := by
  have := c_hi
  have := c_pos
  nlinarith

def B : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | 2 => 11
  | n + 3 => 3 * B (n + 2) + 3 * B (n + 1) + B n - 1

theorem B_rec (n : ℕ) : B (n + 3) = 3 * B (n + 2) + 3 * B (n + 1) + B n - 1 := by
  rw [B]

noncomputable def w (n : ℕ) : ℝ :=
  (1 + c + c ^ 2) * (B n : ℝ) - (B (n + 1) : ℝ) - (c + c ^ 2) / 6

theorem w_rec (n : ℕ) : w (n + 2) = (2 - c - c ^ 2) * w (n + 1) - (c - 1) * w n := by
  have hx : (B (n + 3) : ℝ) = 3 * B (n + 2) + 3 * B (n + 1) + B n - 1 := by
    rw [B_rec]
    push_cast
    ring
  simp only [w, show n + 2 + 1 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl]
  linear_combination
    (c * ((B (n + 1) : ℝ) - 1 / 6) + (B n : ℝ) + 2 * (B (n + 1) : ℝ) - 1 / 2) * c_cube - hx

noncomputable def Q (n : ℕ) : ℝ :=
  w (n + 1) ^ 2 - (2 - c - c ^ 2) * w n * w (n + 1) + (c - 1) * w n ^ 2

theorem Q_succ (n : ℕ) : Q (n + 1) = (c - 1) * Q n := by
  simp only [Q, show n + 1 + 1 = n + 2 from rfl]
  rw [w_rec]
  ring

theorem Q_eq (n : ℕ) : Q n = (c - 1) ^ n * Q 0 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Q_succ, ih, pow_succ]; ring

theorem Q_zero : Q 0 = 7 / 6 * c ^ 2 + c / 6 - 2 := by
  have h0 : B 0 = 1 := rfl
  have h1 : B 1 = 3 := rfl
  have h2 : B 2 = 11 := rfl
  simp only [Q, w, show 0 + 1 = 1 from rfl, show 1 + 1 = 2 from rfl, h0, h1, h2]
  push_cast
  linear_combination (85 / 36 * c ^ 3 + 70 / 9 * c ^ 2 - 5 / 4 * c - 15) * c_cube

theorem Q_bound (n : ℕ) :
    ((c - 1) - (2 - c - c ^ 2) ^ 2 / 4) * w n ^ 2 ≤ Q n := by
  have h : Q n - ((c - 1) - (2 - c - c ^ 2) ^ 2 / 4) * w n ^ 2 =
      (w (n + 1) - (2 - c - c ^ 2) / 2 * w n) ^ 2 := by
    unfold Q
    ring
  have := sq_nonneg (w (n + 1) - (2 - c - c ^ 2) / 2 * w n)
  linarith

/-- The error term stays in `[0, 1)`. -/
theorem err_bounds (n : ℕ) :
    0 ≤ w n + (c + c ^ 2) / 6 ∧ w n + (c + c ^ 2) / 6 < 1 := by
  have hlo := c_lo
  have hhi := c_hi
  have hslo := c_sq_lo
  have hshi := c_sq_hi
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have h0 : B 0 = 1 := rfl
    have h1 : B 1 = 3 := rfl
    simp only [w, show 0 + 1 = 1 from rfl, h0, h1]
    push_cast
    constructor <;> linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hq0 : 0 ≤ c - 1 := by linarith
    have hq1 : c - 1 ≤ 1 := by linarith
    have hQ0 : 0 ≤ Q 0 := by rw [Q_zero]; linarith
    have hpow : (c - 1) ^ (k + 1) ≤ c - 1 := by
      rw [pow_succ]
      have : (c - 1) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
      nlinarith
    have hQ : Q (k + 1) ≤ (c - 1) * Q 0 := by
      rw [Q_eq]
      exact mul_le_mul_of_nonneg_right hpow hQ0
    have hb := Q_bound (k + 1)
    have hd : 0 < (c - 1) - (2 - c - c ^ 2) ^ 2 / 4 := by
      have e : (c - 1) - (2 - c - c ^ 2) ^ 2 / 4 = 3 / 4 * c ^ 2 + 3 / 2 * c - 3 := by
        linear_combination (-c / 4 - 1 / 2) * c_cube
      rw [e]
      linarith
    have hnum : (c - 1) * Q 0 <
        ((c - 1) - (2 - c - c ^ 2) ^ 2 / 4) * ((c + c ^ 2) / 6) ^ 2 := by
      have e : ((c - 1) - (2 - c - c ^ 2) ^ 2 / 4) * ((c + c ^ 2) / 6) ^ 2
          - (c - 1) * (7 / 6 * c ^ 2 + c / 6 - 2) = 13 / 12 * c ^ 2 + 53 / 24 * c - 9 / 2 := by
        linear_combination
          (-c ^ 5 / 144 - c ^ 4 / 36 - c ^ 3 / 72 + 5 * c ^ 2 / 72 + c / 48 - 5 / 4) * c_cube
      rw [Q_zero]
      linarith
    have hsq : w (k + 1) ^ 2 < ((c + c ^ 2) / 6) ^ 2 := by
      by_contra hcon
      have hcon' : ((c + c ^ 2) / 6) ^ 2 ≤ w (k + 1) ^ 2 := not_lt.1 hcon
      have := mul_le_mul_of_nonneg_left hcon' hd.le
      linarith
    have hk : 0 < (c + c ^ 2) / 6 := by linarith
    constructor
    · nlinarith
    · nlinarith

theorem floor_step (n : ℕ) : ⌊(B n : ℝ) / (c - 1)⌋ = B (n + 1) := by
  have hne : c - 1 ≠ 0 := by
    have := c_lo
    intro h
    linarith
  have hdiv : (B n : ℝ) / (c - 1) = (1 + c + c ^ 2) * (B n : ℝ) := by
    rw [div_eq_iff hne]
    linear_combination (-(B n : ℝ)) * c_cube
  rw [hdiv, Int.floor_eq_iff]
  have h := err_bounds n
  unfold w at h
  constructor <;> linarith [h.1, h.2]

theorem a_step (n : ℕ) :
    a (n + 2) = ⌊(a (n + 1) : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1)⌋ := by
  rw [a]

theorem a_succ (n : ℕ) : a (n + 1) = B n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [a_step, ih]
    exact floor_step k

theorem a_zero : a 0 = 0 := rfl

end OMA.A301483Proof

open OMA.S_oeis_a301483 OMA.A301483Proof PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a301483.main := by
  have hrec : ∀ m : ℕ, a (m + 5) = 4 * a (m + 4) - 2 * a (m + 2) - a (m + 1) := by
    intro m
    rw [a_succ (m + 4), a_succ (m + 3), a_succ (m + 1), a_succ m]
    have h1 := B_rec (m + 1)
    have h2 := B_rec m
    simp only [show m + 1 + 3 = m + 4 from rfl, show m + 1 + 2 = m + 3 from rfl,
      show m + 1 + 1 = m + 2 from rfl] at h1
    linarith
  have v1 : a 1 = 1 := rfl
  have v2 : a 2 = 3 := a_succ 1
  have v3 : a 3 = 11 := a_succ 2
  have v4 : a 4 = 42 := a_succ 3
  constructor
  · have h4 : (PowerSeries.C (4 : ℤ) : PowerSeries ℤ) = 4 := map_ofNat _ 4
    have h2 : (PowerSeries.C (2 : ℤ) : PowerSeries ℤ) = 2 := map_ofNat _ 2
    have hpoly : (1 - X) * (1 - 3 * X - 3 * X ^ 2 - X ^ 3) * PowerSeries.mk a =
        PowerSeries.mk a - PowerSeries.C (4 : ℤ) * (X ^ 1 * PowerSeries.mk a)
          + PowerSeries.C (2 : ℤ) * (X ^ 3 * PowerSeries.mk a) + X ^ 4 * PowerSeries.mk a := by
      rw [h4, h2]
      ring
    have hrhs : (X * (1 - X - X ^ 2) : PowerSeries ℤ) = X ^ 1 - X ^ 2 - X ^ 3 := by ring
    rw [hpoly, hrhs]
    ext n
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
    rcases n with _ | _ | _ | _ | _ | m
    · simp [a_zero]
    · simp [a_zero, v1]
    · simp [a_zero, v1, v2]
    · simp [a_zero, v1, v2, v3]
    · simp [a_zero, v1, v2, v3, v4]
    · have h := hrec m
      have e1 : 1 ≤ m + 5 := by omega
      have e3 : 3 ≤ m + 5 := by omega
      have e4 : 4 ≤ m + 5 := by omega
      have n1 : ¬ m + 5 = 1 := by omega
      have n2 : ¬ m + 5 = 2 := by omega
      have n3 : ¬ m + 5 = 3 := by omega
      simp only [e1, e3, e4, n1, n2, n3, if_true, if_false,
        show m + 5 - 1 = m + 4 from rfl, show m + 5 - 3 = m + 2 from rfl,
        show m + 5 - 4 = m + 1 from rfl]
      linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [show m + 5 - 1 = m + 4 from rfl, show m + 5 - 3 = m + 2 from rfl,
      show m + 5 - 4 = m + 1 from rfl]
    exact hrec m
