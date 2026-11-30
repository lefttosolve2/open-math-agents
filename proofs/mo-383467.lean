import OMAStatements.S_mo_383467
import Mathlib

theorem OMA.mo383467_two (x y m : ℕ) (hx : 1 ≤ x) (hxy : x < y) (hym : y ≤ m) :
    x * y ∣ m.factorial := by
  have h1 : x ∣ (y - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
  have h2 : y.factorial = y * (y - 1).factorial := by
    have : y = (y - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [Nat.factorial_succ, ← this]
  have h3 : y.factorial ∣ m.factorial := Nat.factorial_dvd_factorial hym
  refine dvd_trans ?_ h3
  rw [h2, mul_comm x y]
  exact mul_dvd_mul_left y h1

theorem OMA.mo383467_three (x y z m : ℕ) (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z) (hzm : z ≤ m) :
    x * y * z ∣ m.factorial := by
  have h1 : x * y ∣ (z - 1).factorial := OMA.mo383467_two x y (z - 1) hx hxy (by omega)
  have h2 : z.factorial = z * (z - 1).factorial := by
    have : z = (z - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [Nat.factorial_succ, ← this]
  have h3 : z.factorial ∣ m.factorial := Nat.factorial_dvd_factorial hzm
  refine dvd_trans ?_ h3
  rw [h2, mul_comm (x * y) z]
  exact mul_dvd_mul_left z h1

theorem OMA.mo383467_dvd (n : ℕ) (hn : 5 < n) (hp : ¬ n.Prime) :
    2 * n ∣ (n - 1).factorial := by
  have hn0 : 0 < n := by omega
  set a := n.minFac with ha
  have hapr : a.Prime := Nat.minFac_prime (by omega)
  have ha2 : 2 ≤ a := hapr.two_le
  have hsq : a ^ 2 ≤ n := Nat.minFac_sq_le_self hn0 hp
  have hdvd : a ∣ n := Nat.minFac_dvd n
  obtain ⟨b, hb⟩ := hdvd
  have hab : a ≤ b := by
    by_contra h
    replace h := Nat.lt_of_not_le h
    have : a * b < a * a := Nat.mul_lt_mul_of_pos_left h (by omega)
    nlinarith
  rcases Nat.lt_or_ge a 3 with h3 | h3
  · -- a = 2
    have ha2' : a = 2 := by omega
    rw [ha2'] at hb
    subst hb
    rcases Nat.lt_or_ge b 5 with hb5 | hb5
    · have hb3 : 3 ≤ b := by omega
      interval_cases b <;> decide
    · have := OMA.mo383467_two 4 b (2 * b - 1) (by norm_num) (by omega) (by omega)
      have e : 2 * (2 * b) = 4 * b := by ring
      rw [e]; exact this
  · rcases Nat.lt_or_ge a b with hlt | hge
    · have h2b : 2 * b ≤ n := by rw [hb]; nlinarith
      have := OMA.mo383467_three 2 a b (n - 1) (by norm_num) (by omega) hlt
        (by omega)
      have e : 2 * n = 2 * a * b := by rw [hb]; ring
      rw [e]; exact this
    · have hb' : b = a := le_antisymm hge hab
      rw [hb'] at hb
      have h3a : 3 * a ≤ n := by rw [hb]; nlinarith
      have := OMA.mo383467_two a (2 * a) (n - 1) (by omega) (by omega) (by omega)
      have e : 2 * n = a * (2 * a) := by rw [hb]; ring
      rw [e]; exact this

theorem OMA.solution : type_of% @OMA.S_mo_383467.main := by
  intro n hn hp
  obtain ⟨k, hk⟩ := OMA.mo383467_dvd n hn hp
  have hg : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, Real.Gamma_nat_eq_factorial]
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact ne_of_gt this
  have key : Real.pi * Real.Gamma n / (2 * n) = (k : ℝ) * Real.pi := by
    rw [hg, hk]
    push_cast
    field_simp
  rw [key, Real.sin_nat_mul_pi]
  ring
