import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2_H1_R1

-- Step SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1.R1
-- Credit: @survexman
-- H1 := ∀ p : ℕ, p % 210 = 1 →     (193 ∣ p + 4 ∨ 193 ∣ 4 * p + 1 ∨ 199 ∣ p + 9 ∨ 199 ∣ 9 * p + 1) →     ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧       5 * x * y * z = p * (y * z + x * z + x * y)

/- Each progression has an explicit polynomial family. Put `x = (p + r) / 5`, so that
`5 / p - 1 / x = r / (p x)`. Then `y = (p x + u) / r` and `z = (p x + (p x)^2 / u) / r`,
where `u` is a fixed multiple of a square of the progression parameter. -/

/-- `193 ∣ p + 4`: `p = 35701 + 40530 t`, `r = 4829`, `u = 6 (t+1)^2`. -/
private theorem famA (t : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      5 * x * y * z = (35701 + 40530 * t) * (y * z + x * z + x * y) :=
  ⟨8106 + 8106 * t, 59928 + 127962 * t + 68034 * t ^ 2,
    2890450352328 + 6562838723574 * t + 3725271745020 * t ^ 2,
    by positivity, by positivity, by positivity, by ring⟩

/-- `193 ∣ 4 p + 1`: `p = 29191 + 40530 t`, `r = 11339`, `u = 6 (t+1)^2`. -/
private theorem famB (t : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      5 * x * y * z = (29191 + 40530 * t) * (y * z + x * z + x * y) :=
  ⟨8106 + 8106 * t, 20868 + 49842 * t + 28974 * t ^ 2,
    822972171588 + 2285297659974 * t + 1586501213220 * t ^ 2,
    by positivity, by positivity, by positivity, by ring⟩

/-- `199 ∣ p + 9`: `p = 37801 + 41790 t`, `r = 3989`, `u = 9 (t+1)^2`. -/
private theorem famC (t : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      5 * x * y * z = (37801 + 41790 * t) * (y * z + x * z + x * y) :=
  ⟨8358 + 8358 * t, 79203 + 166764 * t + 87561 * t ^ 2,
    2780383983986 + 6147575277522 * t + 3398153097780 * t ^ 2,
    by positivity, by positivity, by positivity, by ring⟩

/-- `199 ∣ 9 p + 1`: `p = 4201 + 41790 t`, `r = 9729`, `u = (3t+1)^2`. -/
private theorem famD (t : ℕ) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      5 * x * y * z = (4201 + 41790 * t) * (y * z + x * z + x * y) :=
  ⟨2786 + 8358 * t, 1203 + 15576 * t + 35901 * t ^ 2,
    14079895158 + 280123209282 * t + 1393281190980 * t ^ 2,
    by positivity, by positivity, by positivity, by ring⟩

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro p hp h
  rcases h with h | h | h | h
  · have e : p = 35701 + 40530 * (p / 40530) := by omega
    rw [e]; exact famA _
  · have e : p = 29191 + 40530 * (p / 40530) := by omega
    rw [e]; exact famB _
  · have e : p = 37801 + 41790 * (p / 41790) := by omega
    rw [e]; exact famC _
  · have e : p = 4201 + 41790 * (p / 41790) := by omega
    rw [e]; exact famD _
