import OMAStatements.S_mo_485549
import Mathlib

open OMA.S_mo_485549

theorem OMA.d485_cases (j : ℕ) : dig j = 0 ∨ dig j = 7 := by
  unfold dig
  split_ifs <;> simp

theorem OMA.d485_le (j : ℕ) : (dig j : ℝ) ≤ 7 := by
  rcases OMA.d485_cases j with h | h <;> rw [h] <;> norm_num

theorem OMA.g485 : HasSum (fun j : ℕ => (7 : ℝ) / 10 ^ (j + 1)) (7 / 9) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 10 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (7 / 10)
  have e : (fun j : ℕ => (7 : ℝ) / 10 ^ (j + 1)) = fun i => 7 / 10 * (1 / 10) ^ i := by
    funext j
    rw [one_div_pow, pow_succ]
    ring
  have e2 : (7 / 9 : ℝ) = 7 / 10 * (1 - 1 / 10)⁻¹ := by norm_num
  rw [e, e2]
  exact h

theorem OMA.le485 (m j : ℕ) : (dig (j + m) : ℝ) / 10 ^ (j + 1) ≤ 7 / 10 ^ (j + 1) := by
  gcongr
  exact OMA.d485_le _

theorem OMA.s485 (m : ℕ) : Summable fun j : ℕ => (dig (j + m) : ℝ) / 10 ^ (j + 1) :=
  Summable.of_nonneg_of_le (fun j => by positivity) (OMA.le485 m) OMA.g485.summable

theorem OMA.tb485 (m : ℕ) : 0 ≤ (∑' j : ℕ, (dig (j + m) : ℝ) / 10 ^ (j + 1)) ∧ (∑' j : ℕ, (dig (j + m) : ℝ) / 10 ^ (j + 1)) < 1 := by
  constructor
  · exact tsum_nonneg fun j => by positivity
  · have := hasSum_le (OMA.le485 m) (OMA.s485 m).hasSum OMA.g485
    linarith

theorem OMA.rec485 (m : ℕ) : 10 * (∑' j : ℕ, (dig (j + m) : ℝ) / 10 ^ (j + 1)) = dig m + (∑' j : ℕ, (dig (j + (m + 1)) : ℝ) / 10 ^ (j + 1)) := by
  rw [(OMA.s485 m).tsum_eq_zero_add]
  have e : (∑' j : ℕ, (dig (j + 1 + m) : ℝ) / 10 ^ (j + 1 + 1)) =
      (∑' j : ℕ, (dig (j + (m + 1)) : ℝ) / 10 ^ (j + 1)) / 10 := by
    rw [← tsum_div_const]
    congr 1
    funext j
    rw [show j + 1 + m = j + (m + 1) by ring, pow_succ]
    ring
  rw [e]
  simp only [zero_add, pow_one]
  ring

/-- The integer formed by the first `m` digits. -/
def OMA.A485 : ℕ → ℕ
  | 0 => 0
  | m + 1 => 10 * OMA.A485 m + dig m

theorem OMA.x485 (m : ℕ) : x * 10 ^ m = (OMA.A485 m : ℝ) + (∑' j : ℕ, (dig (j + m) : ℝ) / 10 ^ (j + 1)) := by
  induction m with
  | zero =>
    simp only [pow_zero, mul_one, OMA.A485, Nat.cast_zero, zero_add]
    unfold x
    simp only [add_zero]
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, OMA.A485]
    push_cast
    have := OMA.rec485 m
    linarith

theorem OMA.floor485 (m : ℕ) : (⌊x * 10 ^ m⌋).toNat = OMA.A485 m := by
  have hb := OMA.tb485 m
  have hf : ⌊x * 10 ^ m⌋ = ((OMA.A485 m : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, OMA.x485]
    push_cast
    constructor <;> linarith [hb.1, hb.2]
  rw [hf, Int.toNat_natCast]

theorem OMA.nd485 (n : ℕ) (hn : 1 ≤ n) (i : ℕ) : digit (10 ^ n) x i ≠ 1 := by
  unfold digit
  have hc : ((10 ^ n : ℕ) : ℝ) ^ (i + 1) = (10 : ℝ) ^ (n * (i + 1)) := by
    push_cast
    rw [← pow_mul]
  rw [hc, OMA.floor485]
  intro h
  have hd : (10 : ℕ) ∣ 10 ^ n := dvd_pow_self 10 (by omega)
  have h2 : OMA.A485 (n * (i + 1)) % 10 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ hd, h]
  obtain ⟨M, hM⟩ : ∃ M, n * (i + 1) = M + 1 := ⟨n * (i + 1) - 1, by
    have : 1 ≤ n * (i + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega⟩
  rw [hM, OMA.A485] at h2
  rcases OMA.d485_cases M with h3 | h3 <;> rw [h3] at h2 <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_485549.main := by
  intro n hn h
  have hlt : 1 < 10 ^ n := Nat.one_lt_pow (by omega) (by norm_num)
  have h1 := h 1 (fun _ => 1) (fun _ => hlt)
  have hz : (fun N : ℕ => (((Finset.range N).filter fun i =>
      ∀ t : Fin 1, digit (10 ^ n) x (i + t) = (fun _ => 1) t).card : ℝ) / N) = fun _ => 0 := by
    funext N
    rw [Finset.filter_false_of_mem]
    · simp
    · intro i _ hi
      exact OMA.nd485 n hn _ (hi 0)
  rw [hz] at h1
  have := tendsto_nhds_unique tendsto_const_nhds h1
  have hpos : (0 : ℝ) < 1 / ((10 ^ n : ℕ) : ℝ) ^ 1 := by positivity
  linarith
