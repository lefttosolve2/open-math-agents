import OMAStatements.S_mo_219943
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
We use period 121, the example in the published answer to MathOverflow 219943.
The recurrence for the approximants preserves coprimality and the absolute value of
the quadratic form (3p + q)² − 10q². This gives an explicit approximation
constant greater than 3 and avoids needing the exact value of the Lagrange number.
-/

namespace OMA.S_mo_219943

private def approximants : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 =>
    let (p, q) := approximants n
    (2 * p + 3 * q, 3 * p + 4 * q)

private def quadraticForm (p q : ℤ) : ℤ :=
  (3 * p + q) ^ 2 - 10 * q ^ 2

private theorem quadraticForm_step (p q : ℤ) :
    quadraticForm (2 * p + 3 * q) (3 * p + 4 * q) = -quadraticForm p q := by
  unfold quadraticForm
  ring

private theorem approximants_properties (n : ℕ) :
    let (p, q) := approximants n
    0 < p ∧ p ≤ q ∧ 7 * q < 10 * p ∧ (n : ℤ) < q ∧
      IsCoprime p q ∧ |quadraticForm p q| = 6 := by
  induction n with
  | zero =>
    norm_num [approximants, quadraticForm]
    exact ⟨1, 0, by norm_num⟩
  | succ n ih =>
    rcases hpair : approximants n with ⟨p, q⟩
    simp only [hpair] at ih
    obtain ⟨hp, hpq, hratio, hnq, hcop, hnorm⟩ := ih
    simp only [approximants, hpair]
    refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
    · obtain ⟨u, v, huv⟩ := hcop
      refine ⟨-4 * u + 3 * v, 3 * u - 2 * v, ?_⟩
      linear_combination huv
    · rw [quadraticForm_step, abs_neg, hnorm]

private theorem period121 (s : ℝ) (hs : s ^ 2 = 10) (hpos : 3 < s) :
    let t := (s - 1) / 3
    t = periodMap [1, 2, 1] t := by
  let t : ℝ := (s - 1) / 3
  have ht : 0 < t := by dsimp [t]; linarith
  have h₁ : 0 < 1 + t := by positivity
  have h₂ : 0 < 2 + 1 / (1 + t) := by positivity
  have h₃ : 0 < 1 + 1 / (2 + 1 / (1 + t)) := by positivity
  change t = periodMap [1, 2, 1] t
  simp only [periodMap, List.foldr_cons, List.foldr_nil, Nat.cast_one, Nat.cast_ofNat]
  calc
    t = (3 + 2 * t) / (4 + 3 * t) := by
      have hd : 4 + 3 * t ≠ 0 := by positivity
      field_simp [hd]
      dsimp [t]
      nlinarith only [hs]
    _ = _ := by field_simp [ne_of_gt h₁, ne_of_gt h₂, ne_of_gt h₃] <;> ring

private theorem approximation_bound (p q : ℤ) (hq : 0 < q)
    (hratio : 7 * q < 10 * p) (hnorm : |quadraticForm p q| = 6) :
    |(Real.sqrt 10 - 1) / 3 - (p : ℝ) / (q : ℝ)| <
      1 / ((31 / 10 : ℝ) * (q : ℝ) ^ 2) := by
  let s : ℝ := Real.sqrt 10
  let t : ℝ := (s - 1) / 3
  let B : ℝ := 3 * p + q + s * q
  have hs : s ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs31 : (31 / 10 : ℝ) < s := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hratioR : (7 : ℝ) * q < 10 * p := by exact_mod_cast hratio
  have hB : (62 / 10 : ℝ) * q < B := by
    dsimp [B]
    linarith only [hratioR, mul_lt_mul_of_pos_right hs31 hqr]
  have hBpos : 0 < B := (show (0 : ℝ) < (62 / 10 : ℝ) * q by positivity).trans hB
  have hden : 0 < 3 * (q : ℝ) * B := by positivity
  have hnormR : |(3 * (p : ℝ) + q) ^ 2 - 10 * (q : ℝ) ^ 2| = 6 := by
    unfold quadraticForm at hnorm
    exact_mod_cast hnorm
  have herror : t - (p : ℝ) / q = -((3 * (p : ℝ) + q) - s * q) / (3 * (q : ℝ)) := by
    dsimp [t]
    field_simp [ne_of_gt hqr]
    ring
  have hproduct : (t - (p : ℝ) / q) * (3 * (q : ℝ) * B) =
      -((3 * (p : ℝ) + q) ^ 2 - 10 * (q : ℝ) ^ 2) := by
    rw [herror]
    calc
      _ = -((3 * (p : ℝ) + q) - s * q) * B := by field_simp [ne_of_gt hqr]
      _ = _ := by
        dsimp only [B]
        linear_combination (q : ℝ) ^ 2 * hs
  have habs : |t - (p : ℝ) / q| * (3 * (q : ℝ) * B) = 6 := by
    calc
      _ = |(t - (p : ℝ) / q) * (3 * (q : ℝ) * B)| := by rw [abs_mul, abs_of_pos hden]
      _ = 6 := by rw [hproduct, abs_neg, hnormR]
  have hepos : 0 < |t - (p : ℝ) / q| := by
    by_contra! h
    have hz := le_antisymm h (abs_nonneg (t - (p : ℝ) / q))
    rw [hz, zero_mul] at habs
    norm_num at habs
  have hcmp : 6 * ((31 / 10 : ℝ) * (q : ℝ) ^ 2) < 3 * (q : ℝ) * B := by
    have hscale := mul_lt_mul_of_pos_left hB (show 0 < 3 * (q : ℝ) by positivity)
    nlinarith only [hscale]
  change |t - (p : ℝ) / q| < 1 / ((31 / 10 : ℝ) * (q : ℝ) ^ 2)
  apply (lt_div_iff₀ (by positivity)).2
  have hscaled := mul_lt_mul_of_pos_left hcmp hepos
  rw [habs] at hscaled
  nlinarith only [hscaled]

end OMA.S_mo_219943

open OMA.S_mo_219943 in
theorem OMA.solution : type_of% @OMA.S_mo_219943.main := by
  let s : ℝ := Real.sqrt 10
  have hs : s ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs3 : 3 < s := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  refine ⟨[1, 2, 1], (s - 1) / 3, 31 / 10, ?_, by decide, by decide,
    by linarith, period121 s hs hs3, by norm_num, ?_⟩
  · intro a ha
    simpa [or_comm, or_left_comm, or_assoc] using ha
  · intro N
    have h := approximants_properties N
    rcases hpair : approximants N with ⟨p, q⟩
    simp only [hpair] at h
    obtain ⟨hp, _, hratio, hq, hcop, hnorm⟩ := h
    have hqpos : 0 < q := by omega
    exact ⟨p, q, hp, hqpos, le_of_lt hq, hcop, approximation_bound p q hqpos hratio hnorm⟩
