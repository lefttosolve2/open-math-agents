import OMAReductions.R_Goormaghtigh_goormaghtigh_conjecture_R1

-- Reduction Goormaghtigh.goormaghtigh_conjecture.R1.H1.R1
-- of step Goormaghtigh.goormaghtigh_conjecture.R1.H1
-- Credit: @galkatz373

/-!
# Complete resolution of `n ∈ {3, 5}`, divisibility & growth bounds, and `y = 2` vs `y ≥ 3` split for Goormaghtigh.goormaghtigh_conjecture.R1.H1

For `repunit x 3 = repunit y n` with `2 ≤ x`, `2 ≤ y`, `x ≠ y`, `3 ≤ n`, and `Odd n`:
1. **`n = 3` eliminated:** `x ^ 2 + x + 1 = y ^ 2 + y + 1` forces `x = y`, contradicting `x ≠ y`.
2. **`n = 5` completely solved via Runge's consecutive-square squeeze:**
   `4 * (y ^ 4 + y ^ 3 + y ^ 2 + y + 1) - 3 = (2 * x + 1) ^ 2` satisfies
   `(2 * y ^ 2 + y) ^ 2 < (2 * x + 1) ^ 2 ≤ (2 * y ^ 2 + y + 1) ^ 2`, with equality iff `y = 2`;
   hence `y ≥ 3` is impossible and `y = 2` uniquely forces `x = 5` and `repunit x 3 = 31`.
3. **Unconditional structure for odd `7 ≤ n`:**
   - `y ^ 3 < x` (from `(y ^ 3) ^ 2 + y ^ 3 + 1 < repunit y 7 ≤ repunit y n = x ^ 2 + x + 1`),
   - `y * (y + 1) ∣ x * (x + 1)` (since `n - 1` is even),
   - `(y - 1) * (x ^ 2 + x + 1) = y ^ n - 1`.
4. **Clean 2-way split for `7 ≤ n` odd:**
   - `H1` (`y = 2`): Ramanujan–Nagell-type equation `2 ^ n - 1 = x ^ 2 + x + 1` (`8 < x`,
     `6 ∣ x * (x + 1)`), forcing `x = 90` (giving `repunit 90 3 = 8191 = repunit 2 13`).
   - `H2` (`3 ≤ y`): `y ^ 3 < x`, `y * (y + 1) ∣ x * (x + 1)`, `(y - 1) * (x ^ 2 + x + 1) = y ^ n - 1`,
     concluding `False` (no solutions exist for `y ≥ 3`, `n ≥ 7` odd; Yuan 2005).
-/

namespace OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1

open Goormaghtigh Finset

private theorem repunit_three (x : ℕ) : repunit x 3 = x ^ 2 + x + 1 := by
  simp [repunit, Finset.sum_range_succ]
  ring

private theorem repunit_five (y : ℕ) : repunit y 5 = y ^ 4 + y ^ 3 + y ^ 2 + y + 1 := by
  simp [repunit, Finset.sum_range_succ]
  ring

private theorem repunit_seven (y : ℕ) :
    repunit y 7 = y ^ 6 + y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + y + 1 := by
  simp [repunit, Finset.sum_range_succ]
  ring

private theorem repunit_mono_digits {y m n : ℕ} (hmn : m ≤ n) :
    repunit y m ≤ repunit y n := by
  unfold repunit
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

private theorem repunit_geom {y n : ℕ} (hy : 2 ≤ y) :
    (y - 1) * repunit y n + 1 = y ^ n := by
  induction n with
  | zero => simp [repunit]
  | succ k ih =>
    unfold repunit at ih ⊢
    rw [Finset.sum_range_succ, mul_add]
    have h1 : (y - 1) * y ^ k + y ^ k = y ^ (k + 1) := by
      have : (y - 1) * y ^ k + 1 * y ^ k = ((y - 1) + 1) * y ^ k := (add_mul _ _ _).symm
      rw [one_mul, Nat.sub_add_cancel (by omega)] at this
      rw [pow_succ']
      exact this
    omega

private theorem repunit_sub_one_eq_mul {y n : ℕ} (hn : 1 ≤ n) :
    repunit y n = 1 + y * repunit y (n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    unfold repunit
    rw [Nat.add_sub_cancel, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, pow_succ']
    omega

private theorem add_one_dvd_repunit_even {y k : ℕ} :
    (y + 1) ∣ repunit y (2 * k) := by
  induction k with
  | zero => simp [repunit]
  | succ m ih =>
    unfold repunit at ih ⊢
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : y ^ (2 * m) + y ^ (2 * m + 1) = (y + 1) * y ^ (2 * m) := by
      rw [pow_succ]; ring
    rw [add_assoc, hpair]
    exact dvd_add ih (dvd_mul_right (y + 1) (y ^ (2 * m)))

private theorem solve_n_eq_five {x y : ℕ} (hy : 2 ≤ y) (heq : repunit x 3 = repunit y 5) :
    repunit x 3 = 31 := by
  rw [repunit_three, repunit_five] at heq
  have hsq : (2 * x + 1) ^ 2 = 4 * y ^ 4 + 4 * y ^ 3 + 4 * y ^ 2 + 4 * y + 1 := by
    nlinarith only [heq]
  have hlo : (2 * y ^ 2 + y) ^ 2 < (2 * x + 1) ^ 2 := by
    have : 0 < 3 * y ^ 2 + 4 * y + 1 := by positivity
    nlinarith only [hsq, this]
  have hgt : 2 * y ^ 2 + y < 2 * x + 1 := by nlinarith only [hlo]
  by_cases hy2 : y = 2
  · subst hy2
    rw [repunit_three]
    omega
  · exfalso
    have hy3 : 3 ≤ y := by omega
    have hhi : (2 * x + 1) ^ 2 < (2 * y ^ 2 + y + 1) ^ 2 := by
      have : 0 < y * (y - 2) := mul_pos (by omega) (by omega)
      have hdiff : (2 * y ^ 2 + y + 1) ^ 2 - (4 * y ^ 4 + 4 * y ^ 3 + 4 * y ^ 2 + 4 * y + 1) =
          y ^ 2 - 2 * y := by
        zify [show 2 * y ≤ y ^ 2 by nlinarith only [hy3],
              show 4 * y ^ 4 + 4 * y ^ 3 + 4 * y ^ 2 + 4 * y + 1 ≤ (2 * y ^ 2 + y + 1) ^ 2 by nlinarith only [hy3]]
        ring
      nlinarith only [hsq, hy3]
    have hlt : 2 * x + 1 < 2 * y ^ 2 + y + 1 := by nlinarith only [hhi]
    omega

/-- Base `y = 2`, odd `n ≥ 7`: Ramanujan–Nagell-type equation `2 ^ n - 1 = x ^ 2 + x + 1` with
`8 < x` and `6 ∣ x * (x + 1)` has the unique solution `x = 90` (`repunit 90 3 = 8191`). -/
def H1 : Prop :=
  ∀ x n : ℕ, 8 < x → 7 ≤ n → Odd n →
    6 ∣ x * (x + 1) →
    x ^ 2 + x + 1 = 2 ^ n - 1 →
    x = 90

/-- Base `y ≥ 3`, odd `n ≥ 7`: no solutions to `(y - 1) * (x ^ 2 + x + 1) = y ^ n - 1` with
`y ^ 3 < x` and `y * (y + 1) ∣ x * (x + 1)` (Yuan 2005). -/
def H2 : Prop :=
  ∀ x y n : ℕ, 3 ≤ y → y ^ 3 < x → 7 ≤ n → Odd n →
    y * (y + 1) ∣ x * (x + 1) →
    (y - 1) * (x ^ 2 + x + 1) = y ^ n - 1 →
    False

theorem main : H1 → H2 → OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1.H1 := by
  intro hBase2 hBaseGe3 x y n hx hy hxy hn hodd heq
  by_cases hn3 : n = 3
  · subst hn3
    rw [repunit_three, repunit_three] at heq
    exfalso
    exact hxy (by nlinarith only [heq])
  by_cases hn5 : n = 5
  · subst hn5
    exact Or.inl (solve_n_eq_five hy heq)
  have hn7 : 7 ≤ n := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  have hge7 : repunit y 7 ≤ repunit y n := repunit_mono_digits hn7
  have hy3_lt : y ^ 3 < x := by
    rw [repunit_three] at heq
    rw [repunit_seven] at hge7
    have h1 : (y ^ 3) ^ 2 + y ^ 3 + 1 < y ^ 6 + y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + y + 1 := by
      have : 0 < y ^ 5 + y ^ 4 + y ^ 2 + y := by positivity
      nlinarith only [this]
    nlinarith only [heq, hge7, h1]
  have hdvd : y * (y + 1) ∣ x * (x + 1) := by
    have h1 : x * (x + 1) = y * repunit y (n - 1) := by
      have hsub := repunit_sub_one_eq_mul (y := y) (by omega : 1 ≤ n)
      rw [repunit_three] at heq
      have : x ^ 2 + x = x * (x + 1) := by ring
      omega
    rw [h1]
    obtain ⟨k, rfl⟩ := hodd
    have hk : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hk]
    exact Nat.mul_dvd_mul_left y add_one_dvd_repunit_even
  have hgeom : (y - 1) * (x ^ 2 + x + 1) = y ^ n - 1 := by
    have hg := repunit_geom (n := n) hy
    rw [← heq, repunit_three] at hg
    omega
  by_cases hy2 : y = 2
  · subst hy2
    have hx8 : 8 < x := by simpa using hy3_lt
    have h6 : 6 ∣ x * (x + 1) := by simpa using hdvd
    have h2n : x ^ 2 + x + 1 = 2 ^ n - 1 := by simpa using hgeom
    have hx90 := hBase2 x n hx8 hn7 hodd h6 h2n
    right
    rw [hx90, repunit_three]
    norm_num
  · exfalso
    exact hBaseGe3 x y n (by omega) hy3_lt hn7 hodd hdvd hgeom

end OMA.R_Goormaghtigh_goormaghtigh_conjecture_R1_H1_R1
