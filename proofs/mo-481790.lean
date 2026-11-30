import OMAStatements.S_mo_481790
import Mathlib

/-!
Proof of the formalised statement for MathOverflow question 481790
(https://mathoverflow.net/questions/481790): the non-lazy random walk on a path.

Sketch.
* Total variation. With the sign vector `s j = (-1)^j` one has `P s = -s` (every neighbour has
  the opposite parity and rows sum to one), hence `P^t s = (-1)^t s`, while `π · s = 0`
  (telescoping sum of `deg j * (-1)^j`). So
  `∑ |P^t(0,j) - π j| ≥ |∑ (P^t(0,j) - π j) s j| = 1`.
* Euclidean bound. Every entry of `P^2` lies in `[0, 3/4]` and rows of `P^2` sum to one, so
  `ν = μ P^2` is a probability vector with entries at most `3/4`; and `0 ≤ π j ≤ 1/(n-1)`. Hence
  `∑ (ν j - π j)^2 ≤ ∑ (3/4 ν j + 1/(n-1)^2) = 3/4 + n/(n-1)^2 ≤ 3/4 + 21/400 < 81/100`.

AI-assisted (Claude). Credit @timlantin.
-/

namespace OMA.P481790

open OMA.S_mo_481790
open scoped BigOperators Matrix

lemma sum_succ (n : ℕ) (i : Fin n) (f : Fin n → ℝ) :
    ∑ j : Fin n, (if i.val + 1 = j.val then f j else 0)
      = if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i.val + 1, h⟩ : Fin n)]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h'
      apply hb
      ext
      simp
      omega
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    have := j.isLt
    omega

lemma sum_pred (n : ℕ) (i : Fin n) (f : Fin n → ℝ) :
    ∑ j : Fin n, (if j.val + 1 = i.val then f j else 0)
      = if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin n)]
    · rw [if_pos]
      simp
      omega
    · intro b _ hb
      rw [if_neg]
      intro h'
      apply hb
      ext
      simp
      omega
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    omega

lemma sum_mul_trans (n : ℕ) (i : Fin n) (f : Fin n → ℝ) :
    ∑ j, transition n i j * f j
      = (degree n i)⁻¹ * ((if h : i.val + 1 < n then f ⟨i.val + 1, h⟩ else 0)
          + (if h : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0)) := by
  have key : ∀ j, transition n i j * f j
      = (if i.val + 1 = j.val then (degree n i)⁻¹ * f j else 0)
        + (if j.val + 1 = i.val then (degree n i)⁻¹ * f j else 0) := by
    intro j
    unfold transition
    by_cases h1 : i.val + 1 = j.val
    · have h2 : ¬ (j.val + 1 = i.val) := by omega
      rw [if_pos (Or.inl h1), if_pos h1, if_neg h2, add_zero]
    · by_cases h2 : j.val + 1 = i.val
      · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (by tauto), if_neg h1, if_neg h2]; ring
  have e1 := sum_succ n i (fun j => (degree n i)⁻¹ * f j)
  have e2 := sum_pred n i (fun j => (degree n i)⁻¹ * f j)
  rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib, e1, e2]
  split_ifs <;> ring

lemma trans_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ transition n i j := by
  unfold transition degree
  split_ifs <;> norm_num

lemma row_sum (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : ∑ j, transition n i j = 1 := by
  have h := sum_mul_trans n i (fun _ => (1 : ℝ))
  simp only [mul_one, dite_eq_ite] at h
  rw [h]
  have := i.isLt
  unfold degree
  split_ifs <;> first | omega | norm_num

lemma sq_apply_le (n : ℕ) (hn : 21 ≤ n) (i j : Fin n) :
    ((transition n) ^ 2) i j ≤ 3 / 4 := by
  rw [pow_two, Matrix.mul_apply, sum_mul_trans]
  have := i.isLt
  have := j.isLt
  simp only [transition, degree]
  split_ifs <;> first | omega | (simp only [false_or] at *; omega) | norm_num

lemma sq_apply_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ ((transition n) ^ 2) i j := by
  rw [pow_two, Matrix.mul_apply]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (trans_nonneg n i k) (trans_nonneg n k j))

lemma sq_row_sum (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : ∑ j, ((transition n) ^ 2) i j = 1 := by
  rw [pow_two]
  simp_rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, row_sum n hn, mul_one]
  exact row_sum n hn i

/-- The sign vector. -/
def s (n : ℕ) (j : Fin n) : ℝ := (-1) ^ j.val

lemma trans_s (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    ∑ j, transition n i j * s n j = - s n i := by
  rw [sum_mul_trans]
  have hlt := i.isLt
  simp only [s, degree]
  by_cases h0 : i.val = 0
  · have h1 : i.val + 1 < n := by omega
    have h2 : ¬ (0 < i.val) := by omega
    rw [dif_pos h1, dif_neg h2, if_pos (Or.inl h0), h0]
    norm_num
  · obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
    have h2 : 0 < i.val := by omega
    by_cases h1 : i.val + 1 = n
    · have h3 : ¬ (i.val + 1 < n) := by omega
      rw [dif_neg h3, dif_pos h2, if_pos (Or.inr h1)]
      simp only [hk, Nat.add_sub_cancel]
      ring
    · have h3 : i.val + 1 < n := by omega
      rw [dif_pos h3, dif_pos h2, if_neg (by omega)]
      simp only [hk, Nat.add_sub_cancel]
      ring

lemma pow_s (n : ℕ) (hn : 2 ≤ n) (t : ℕ) (i : Fin n) :
    ∑ j, ((transition n) ^ t) i j * s n j = (-1) ^ t * s n i := by
  induction t generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, trans_s n hn, mul_neg, Finset.sum_neg_distrib, ih]
    ring

lemma deg_s (n : ℕ) (hn : 2 ≤ n) : ∑ j : Fin n, degree n j * s n j = 0 := by
  let F : ℕ → ℝ := fun j => (if j = 0 ∨ j + 1 = n then (1 : ℝ) else 2) * (-1) ^ j
  let g : ℕ → ℝ := fun k => if k = 0 ∨ k = n then (0 : ℝ) else (-1) ^ (k + 1)
  have e : ∑ j : Fin n, degree n j * s n j = ∑ j : Fin n, F j.val := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [degree, s, F]
  rw [e, Fin.sum_univ_eq_sum_range F n]
  have e2 : ∀ j ∈ Finset.range n, F j = g (j + 1) - g j := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    simp only [F, g]
    by_cases h0 : j = 0
    · subst h0
      rw [if_pos (Or.inl rfl), if_neg (by omega), if_pos (Or.inl rfl)]
      norm_num
    · by_cases h1 : j + 1 = n
      · rw [if_pos (Or.inr h1), if_pos (Or.inr h1), if_neg (by omega)]
        ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring
  rw [Finset.sum_congr rfl e2, Finset.sum_range_sub]
  simp [g]

lemma stat_s (n : ℕ) (hn : 2 ≤ n) : ∑ j : Fin n, stationary n j * s n j = 0 := by
  have : ∀ j : Fin n, stationary n j * s n j
      = (degree n j * s n j) / (2 * ((n - 1 : ℕ) : ℝ)) := by
    intro j
    unfold stationary
    ring
  simp_rw [this]
  rw [← Finset.sum_div, deg_s n hn, zero_div]

lemma abs_s (n : ℕ) (j : Fin n) : |s n j| = 1 := by
  simp [s]

theorem part1 (n : ℕ) (hn : 2 ≤ n) (t : ℕ) :
    1 ≤ ∑ j, |((transition n) ^ t) ⟨0, by omega⟩ j - stationary n j| := by
  have h1 : ∑ j, (((transition n) ^ t) ⟨0, by omega⟩ j - stationary n j) * s n j
      = (-1) ^ t * s n ⟨0, by omega⟩ := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, pow_s n hn, stat_s n hn, sub_zero]
  have h2 : |(-1 : ℝ) ^ t * s n ⟨0, by omega⟩| = 1 := by
    simp [s]
  calc (1 : ℝ) = |∑ j, (((transition n) ^ t) ⟨0, by omega⟩ j - stationary n j) * s n j| := by
        rw [h1, h2]
    _ ≤ ∑ j, |(((transition n) ^ t) ⟨0, by omega⟩ j - stationary n j) * s n j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |((transition n) ^ t) ⟨0, by omega⟩ j - stationary n j| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_s, mul_one]

theorem part2 (n : ℕ) (hn : 21 ≤ n) (μ : Fin n → ℝ) (hμ : probVec μ) :
    ∑ j, ((μ ᵥ* (transition n) ^ 2) j - stationary n j) ^ 2 < (9 / 10 : ℝ) ^ 2 := by
  obtain ⟨hμ0, hμ1⟩ := hμ
  have hνj : ∀ j, (μ ᵥ* (transition n) ^ 2) j = ∑ i, μ i * ((transition n) ^ 2) i j := by
    intro j; rfl
  have hν0 : ∀ j, 0 ≤ (μ ᵥ* (transition n) ^ 2) j := by
    intro j
    rw [hνj]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hμ0 i) (sq_apply_nonneg n i j))
  have hν34 : ∀ j, (μ ᵥ* (transition n) ^ 2) j ≤ 3 / 4 := by
    intro j
    rw [hνj]
    calc ∑ i, μ i * ((transition n) ^ 2) i j ≤ ∑ i, μ i * (3 / 4) :=
          Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_left (sq_apply_le n hn i j) (hμ0 i))
      _ = 3 / 4 := by rw [← Finset.sum_mul, hμ1, one_mul]
  have hν1 : ∑ j, (μ ᵥ* (transition n) ^ 2) j = 1 := by
    simp_rw [hνj]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sq_row_sum n (by omega), mul_one]
    exact hμ1
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hn' : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set d : ℝ := 1 / ((n : ℝ) - 1) with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d * ((n : ℝ) - 1) = 1 := by
    rw [hd]; field_simp
  have hd20 : d ≤ 1 / 20 := by nlinarith
  have hπ : ∀ j, 0 ≤ stationary n j ∧ stationary n j ≤ d := by
    intro j
    have e : stationary n j = degree n j / 2 * d := by
      unfold stationary
      rw [hcast, hd]
      field_simp
    rw [e]
    unfold degree
    split_ifs
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  have hterm : ∀ j, ((μ ᵥ* (transition n) ^ 2) j - stationary n j) ^ 2
      ≤ 3 / 4 * (μ ᵥ* (transition n) ^ 2) j + d ^ 2 := by
    intro j
    obtain ⟨p0, p1⟩ := hπ j
    have a0 := hν0 j
    have a1 := hν34 j
    nlinarith [mul_nonneg a0 p0, mul_nonneg a0 (sub_nonneg.mpr a1),
      mul_nonneg (sub_nonneg.mpr p1) (add_nonneg hd0.le p0)]
  have hsum : ∑ j : Fin n, (3 / 4 * (μ ᵥ* (transition n) ^ 2) j + d ^ 2)
      = 3 / 4 + (n : ℝ) * d ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hν1]
    simp
  have hnd : (n : ℝ) * d ^ 2 = (1 + d) * d := by
    have : (n : ℝ) * d = 1 + d := by linarith
    rw [← this]; ring
  calc ∑ j, ((μ ᵥ* (transition n) ^ 2) j - stationary n j) ^ 2
      ≤ ∑ j : Fin n, (3 / 4 * (μ ᵥ* (transition n) ^ 2) j + d ^ 2) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = 3 / 4 + (1 + d) * d := by rw [hsum, hnd]
    _ < (9 / 10 : ℝ) ^ 2 := by nlinarith

end OMA.P481790

theorem OMA.solution : type_of% @OMA.S_mo_481790.main :=
  ⟨OMA.P481790.part1, OMA.P481790.part2⟩
