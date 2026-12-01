import OMAStatements.S_mo_485549
import Mathlib

namespace OMA.MO485549P

open OMA.S_mo_485549

lemma dig_cases (j : ℕ) : dig j = 0 ∨ dig j = 7 := by
  unfold dig; split_ifs <;> simp

lemma dig_le (j : ℕ) : dig j ≤ 7 := by rcases dig_cases j with h | h <;> omega

noncomputable def fx (j : ℕ) : ℝ := (dig j : ℝ) / 10 ^ (j + 1)

lemma fx_nonneg (j : ℕ) : 0 ≤ fx j := by unfold fx; positivity

lemma fx_le (j : ℕ) : fx j ≤ 7 * (1 / 10 : ℝ) ^ j := by
  unfold fx
  have h7 : (dig j : ℝ) ≤ 7 := by exact_mod_cast dig_le j
  rw [div_le_iff₀ (by positivity)]
  have e : 7 * (1 / 10 : ℝ) ^ j * 10 ^ (j + 1) = 70 := by
    rw [pow_succ, one_div, inv_pow]; field_simp; norm_num
  rw [e]; linarith

lemma fx_summable : Summable fx :=
  Summable.of_nonneg_of_le fx_nonneg fx_le
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 7)

lemma tail_lt (m : ℕ) : (∑' j, fx (j + m)) * 10 ^ m < 1 := by
  have hs : Summable (fun j => fx (j + m)) := (summable_nat_add_iff m).mpr fx_summable
  rw [← tsum_mul_right]
  have hle : ∀ j, fx (j + m) * 10 ^ m ≤ 7 / 10 * (1 / 10 : ℝ) ^ j := by
    intro j
    unfold fx
    have h7 : (dig (j + m) : ℝ) ≤ 7 := by exact_mod_cast dig_le (j + m)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have e : (7 / 10 * (1 / 10 : ℝ) ^ j) * 10 ^ (j + m + 1) = 7 * 10 ^ m := by
      rw [pow_add, pow_add, one_div, inv_pow]; field_simp
    rw [e]
    nlinarith [pow_pos (show (0:ℝ) < 10 by norm_num) m]
  have hsum : Summable (fun j : ℕ => 7 / 10 * (1 / 10 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc ∑' j, fx (j + m) * 10 ^ m ≤ ∑' j : ℕ, 7 / 10 * (1 / 10 : ℝ) ^ j :=
        (hs.mul_right _).tsum_le_tsum hle hsum
    _ = 7 / 10 * (1 - 1 / 10)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ < 1 := by norm_num

def A : ℕ → ℕ
  | 0 => 0
  | m + 1 => 10 * A m + dig m

lemma A_real (m : ℕ) : (A m : ℝ) = (∑ j ∈ Finset.range m, fx j) * 10 ^ m := by
  induction m with
  | zero => simp [A]
  | succ m ih =>
    rw [A, Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, ih]
    unfold fx
    rw [pow_succ]
    field_simp
    push_cast
    ring

lemma floor_eq (m : ℕ) : ⌊x * 10 ^ m⌋ = (A m : ℤ) := by
  have hx : x = (∑ j ∈ Finset.range m, fx j) + ∑' j, fx (j + m) := by
    rw [Summable.sum_add_tsum_nat_add m fx_summable]; rfl
  rw [Int.floor_eq_iff]
  have h1 := tail_lt m
  have h0 : 0 ≤ (∑' j, fx (j + m)) * 10 ^ m :=
    mul_nonneg (tsum_nonneg (fun j => fx_nonneg _)) (by positivity)
  have hA := A_real m
  push_cast
  rw [hx, add_mul, ← hA]
  constructor <;> linarith

lemma digit_mod (n : ℕ) (hn : 1 ≤ n) (i : ℕ) :
    digit (10 ^ n) x i % 10 = dig (n * (i + 1) - 1) := by
  unfold digit
  have e : ((10 ^ n : ℕ) : ℝ) ^ (i + 1) = (10 : ℝ) ^ (n * (i + 1)) := by
    push_cast; rw [← pow_mul]
  rw [e, floor_eq, Int.toNat_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega))]
  obtain ⟨m, hm⟩ : ∃ m, n * (i + 1) = m + 1 := ⟨n * (i + 1) - 1, by
    have : 1 ≤ n * (i + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega⟩
  rw [hm, A, Nat.add_sub_cancel]
  have := dig_le m
  omega

theorem solved : ∀ n : ℕ, 1 ≤ n → ¬ IsNormalIn (10 ^ n) x := by
  intro n hn hnorm
  have hb : 1 < 10 ^ n := Nat.one_lt_pow (by omega) (by norm_num)
  have h := hnorm 1 (fun _ => 1) (fun _ => hb)
  have hzero : ∀ N : ℕ, ((Finset.range N).filter
      fun i => ∀ t : Fin 1, digit (10 ^ n) x (i + t) = 1).card = 0 := by
    intro N
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hall
    have h1 := hall 0
    simp only [Fin.val_zero, add_zero] at h1
    have h2 := digit_mod n hn i
    rw [h1] at h2
    rcases dig_cases (n * (i + 1) - 1) with h3 | h3 <;> omega
  simp only [hzero, Nat.cast_zero, zero_div] at h
  have h3 := tendsto_nhds_unique tendsto_const_nhds h
  have hpos : (0:ℝ) < 1 / ((10 ^ n : ℕ) : ℝ) ^ 1 := by positivity
  linarith

end OMA.MO485549P

theorem OMA.solution : type_of% @OMA.S_mo_485549.main := OMA.MO485549P.solved
