import OMAStatements.S_mo_266630
import Mathlib

namespace OMA_mo_266630

open OMA.S_mo_266630

/-- If `d : ℕ` is not a square and `(a, b) ≠ (0, 0)` in `ℤ × ℤ`, then `a^2 - d * b^2 ≠ 0`. -/
private lemma sq_sub_mul_sq_ne_zero {d : ℕ} (hnsq : ¬ IsSquare d) {a b : ℤ}
    (hne : (a, b) ≠ (0, 0)) : a ^ 2 - (d : ℤ) * b ^ 2 ≠ 0 := by
  intro h
  by_cases hb : b = 0
  · subst hb
    have ha : a = 0 := by nlinarith
    exact hne (Prod.ext ha rfl)
  · have hnat : a.natAbs ^ 2 = d * b.natAbs ^ 2 := by
      have hz : (a.natAbs : ℤ) ^ 2 = (d : ℤ) * (b.natAbs : ℤ) ^ 2 := by
        rw [Int.natAbs_sq, Int.natAbs_sq]; linarith
      exact_mod_cast hz
    have hbnz : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
    have hdvd : b.natAbs ∣ a.natAbs := by
      rw [← Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)]
      exact ⟨d, by rw [hnat, mul_comm]⟩
    obtain ⟨k, hk⟩ := hdvd
    have hdk : d = k * k := by
      have h1 : (b.natAbs ^ 2) * (k * k) = (b.natAbs ^ 2) * d := by
        have : a.natAbs ^ 2 = b.natAbs ^ 2 * (k * k) := by rw [hk]; ring
        linarith
      exact (Nat.mul_left_cancel (Nat.pos_of_ne_zero (pow_ne_zero 2 hbnz)) h1).symm
    exact hnsq ⟨k, hdk⟩

/-- Pell sequence for `x^2 - 2 y^2 = 1`: `(x_0, y_0) = (1, 0)`, `(x_{n+1}, y_{n+1}) = (3x_n + 4y_n, 2x_n + 3y_n)`. -/
private def pell : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (3 * (pell n).1 + 4 * (pell n).2, 2 * (pell n).1 + 3 * (pell n).2)

private lemma pell_eq (n : ℕ) : ((pell n).1 : ℝ) ^ 2 - 2 * ((pell n).2 : ℝ) ^ 2 = 1 := by
  induction n with
  | zero => simp [pell]
  | succ n ih =>
    simp only [pell, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    nlinarith

private lemma pell_plus (n : ℕ) :
    plusForm 2 (pell n) = (3 + 2 * Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp [pell, plusForm]
  | succ n ih =>
    unfold plusForm at ih ⊢
    simp only [pell, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat, pow_succ] at ih ⊢
    rw [← ih]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination -2 * ((pell n).2 : ℝ) * hsq

private lemma pell_minus (n : ℕ) :
    minusForm 2 (pell n) = (3 - 2 * Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp [pell, minusForm]
  | succ n ih =>
    unfold minusForm at ih ⊢
    simp only [pell, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Nat.cast_ofNat, pow_succ] at ih ⊢
    rw [← ih]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination -2 * ((pell n).2 : ℝ) * hsq

private lemma pell_pos (n : ℕ) : 0 < (pell n).1 ∧ 0 ≤ (pell n).2 := by
  induction n with
  | zero => simp [pell]
  | succ n ih =>
    simp only [pell]
    exact ⟨by omega, by omega⟩

private lemma pell_strictMono : ∀ n, (pell n).1 < (pell (n + 1)).1 := fun n => by
  have ⟨h1, h2⟩ := pell_pos n
  simp only [pell]
  omega

end OMA_mo_266630

theorem OMA.solution : type_of% @OMA.S_mo_266630.main := by
  constructor
  · intro d B T p q hnsq hB hT hp hq hpq
    have hBpos : 0 < B := by linarith
    have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hBpos
    have hTpos : 0 < T := by linarith
    have h1sqd : 0 < 1 + Real.sqrt d := by linarith [Real.sqrt_nonneg (d : ℝ)]
    have hne : (p.1 - q.1, p.2 - q.2) ≠ (0, 0) := by
      intro h
      apply hpq
      exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h)) (sub_eq_zero.mp (congrArg Prod.snd h))
    have hnz : (p.1 - q.1) ^ 2 - (d : ℤ) * (p.2 - q.2) ^ 2 ≠ 0 :=
      OMA_mo_266630.sq_sub_mul_sq_ne_zero hnsq hne
    have hge1 : (1 : ℝ) ≤ |((p.1 : ℝ) - q.1) ^ 2 - (d : ℝ) * ((p.2 : ℝ) - q.2) ^ 2| := by
      have hint : (1 : ℤ) ≤ |(p.1 - q.1) ^ 2 - (d : ℤ) * (p.2 - q.2) ^ 2| :=
        Int.one_le_abs hnz
      have hcast : ((|(p.1 - q.1) ^ 2 - (d : ℤ) * (p.2 - q.2) ^ 2| : ℤ) : ℝ) =
          |((p.1 : ℝ) - q.1) ^ 2 - (d : ℝ) * ((p.2 : ℝ) - q.2) ^ 2| := by
        push_cast; rfl
      rw [← hcast]
      exact_mod_cast hint
    have hfac : |((p.1 : ℝ) - q.1) ^ 2 - (d : ℝ) * ((p.2 : ℝ) - q.2) ^ 2| =
        |OMA.S_mo_266630.minusForm d p - OMA.S_mo_266630.minusForm d q| *
        |OMA.S_mo_266630.plusForm d p - OMA.S_mo_266630.plusForm d q| := by
      rw [← abs_mul]
      congr 1
      unfold OMA.S_mo_266630.minusForm OMA.S_mo_266630.plusForm
      have hsqd : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
      nlinarith
    have hminus_lt : |OMA.S_mo_266630.minusForm d p - OMA.S_mo_266630.minusForm d q| <
        2 * Real.sqrt B / T := by
      have htri : |OMA.S_mo_266630.minusForm d p - OMA.S_mo_266630.minusForm d q| ≤
          |OMA.S_mo_266630.minusForm d p| + |OMA.S_mo_266630.minusForm d q| := abs_sub _ _
      have h2eq : 2 * Real.sqrt B / T = Real.sqrt B / T + Real.sqrt B / T := by ring
      linarith [hp.2.1, hq.2.1]
    have hplus_pos : 0 < |OMA.S_mo_266630.plusForm d p - OMA.S_mo_266630.plusForm d q| := by
      by_contra hle
      push_neg at hle
      have h0 : |OMA.S_mo_266630.plusForm d p - OMA.S_mo_266630.plusForm d q| = 0 :=
        le_antisymm hle (abs_nonneg _)
      rw [hfac, h0, mul_zero] at hge1
      linarith
    have hplus_gt : T / (2 * Real.sqrt B) <
        |OMA.S_mo_266630.plusForm d p - OMA.S_mo_266630.plusForm d q| := by
      have hprod : (1 : ℝ) < (2 * Real.sqrt B / T) *
          |OMA.S_mo_266630.plusForm d p - OMA.S_mo_266630.plusForm d q| := by
        calc (1 : ℝ)
            ≤ |OMA.S_mo_266630.minusForm d p - OMA.S_mo_266630.minusForm d q| *
                |OMA.S_mo_266630.plusForm d p - OMA.S_mo_266630.plusForm d q| := by
              rw [← hfac]; exact hge1
          _ < (2 * Real.sqrt B / T) *
                |OMA.S_mo_266630.plusForm d p - OMA.S_mo_266630.plusForm d q| :=
              mul_lt_mul_of_pos_right hminus_lt hplus_pos
      rw [div_lt_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hprod hTpos
      field_simp [ne_of_gt hTpos] at hmul
      linarith
    have hplus_le : |OMA.S_mo_266630.plusForm d p - OMA.S_mo_266630.plusForm d q| ≤
        (1 + Real.sqrt d) * max |(p.1 : ℝ) - q.1| |(p.2 : ℝ) - q.2| := by
      have heq : OMA.S_mo_266630.plusForm d p - OMA.S_mo_266630.plusForm d q =
          ((p.1 : ℝ) - q.1) + Real.sqrt d * ((p.2 : ℝ) - q.2) := by
        unfold OMA.S_mo_266630.plusForm; ring
      rw [heq]
      calc |((p.1 : ℝ) - q.1) + Real.sqrt d * ((p.2 : ℝ) - q.2)|
          ≤ |(p.1 : ℝ) - q.1| + |Real.sqrt d * ((p.2 : ℝ) - q.2)| := abs_add_le _ _
        _ = |(p.1 : ℝ) - q.1| + Real.sqrt d * |(p.2 : ℝ) - q.2| := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ max |(p.1 : ℝ) - q.1| |(p.2 : ℝ) - q.2| +
            Real.sqrt d * max |(p.1 : ℝ) - q.1| |(p.2 : ℝ) - q.2| := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = (1 + Real.sqrt d) * max |(p.1 : ℝ) - q.1| |(p.2 : ℝ) - q.2| := by ring
    rw [div_lt_iff₀ (by positivity)]
    have h1 : T < (2 * Real.sqrt B) * |OMA.S_mo_266630.plusForm d p - OMA.S_mo_266630.plusForm d q| := by
      rwa [div_lt_iff₀ (by positivity), mul_comm] at hplus_gt
    have h2 : (2 * Real.sqrt B) * |OMA.S_mo_266630.plusForm d p - OMA.S_mo_266630.plusForm d q| ≤
        (2 * Real.sqrt B) * ((1 + Real.sqrt d) * max |(p.1 : ℝ) - q.1| |(p.2 : ℝ) - q.2|) :=
      mul_le_mul_of_nonneg_left hplus_le (by positivity)
    linarith
  · -- Part 2: `d = 2, B = 4, T = 3` via Pell solutions
    intro ε hε
    have hsq2_lo : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsq2_hi : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hbase_pos : 0 < (3 - 2 * Real.sqrt 2 : ℝ) := by linarith
    have hbase_lt : (3 - 2 * Real.sqrt 2 : ℝ) < 1 / 2 := by
      have hsq2_gt : (5 / 4 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    -- Pick `n ≥ 2` such that `2 * (1 / 2) ^ n < ε`
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    let n : ℕ := max m 2
    have hn2 : 2 ≤ n := le_max_right m 2
    have hnm : m ≤ n := le_max_left m 2
    have hadm : ∀ k, 2 ≤ k → OMA.S_mo_266630.admissible 2 4 3 (OMA_mo_266630.pell k) := by
      intro k hk
      have hsq4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      refine ⟨?_, ?_, ?_⟩
      · have heq := OMA_mo_266630.pell_eq k
        simp only [Nat.cast_ofNat]
        rw [heq]; norm_num
      · rw [OMA_mo_266630.pell_minus, abs_of_pos (pow_pos hbase_pos k), hsq4]
        calc (3 - 2 * Real.sqrt 2) ^ k
            ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (le_of_lt hbase_pos) (le_of_lt hbase_lt) k
          _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
          _ < 2 / 3 := by norm_num
      · rw [OMA_mo_266630.pell_plus, abs_of_pos (pow_pos (by linarith) k), hsq4]
        calc (2 : ℝ) * 3 < (5 : ℝ) ^ 2 := by norm_num
          _ ≤ (5 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
          _ ≤ (3 + 2 * Real.sqrt 2) ^ k := pow_le_pow_left₀ (by norm_num) (by linarith) k
    refine ⟨OMA_mo_266630.pell n, OMA_mo_266630.pell (n + 1), ?_,
      hadm n hn2, hadm (n + 1) (by omega), ?_⟩
    · intro h
      have := OMA_mo_266630.pell_strictMono n
      rw [h] at this
      omega
    · rw [OMA_mo_266630.pell_minus, OMA_mo_266630.pell_minus]
      have h1 : (3 - 2 * Real.sqrt 2) ^ n ≤ (1 / 2 : ℝ) ^ n :=
        pow_le_pow_left₀ (le_of_lt hbase_pos) (le_of_lt hbase_lt) n
      have h2 : (3 - 2 * Real.sqrt 2) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
        pow_le_pow_left₀ (le_of_lt hbase_pos) (le_of_lt hbase_lt) (n + 1)
      have h3 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm
      have h4 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have htri : |(3 - 2 * Real.sqrt 2) ^ n - (3 - 2 * Real.sqrt 2) ^ (n + 1)| ≤
          |(3 - 2 * Real.sqrt 2) ^ n| + |(3 - 2 * Real.sqrt 2) ^ (n + 1)| := abs_sub _ _
      rw [abs_of_pos (pow_pos hbase_pos n), abs_of_pos (pow_pos hbase_pos (n + 1))] at htri
      linarith
