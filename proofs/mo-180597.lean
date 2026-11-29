import OMAStatements.S_mo_180597
import Mathlib

namespace OMA.B180597

open OMA.S_mo_180597 Finset

def tbl : List ℤ := [
  1, -1, 1, -1, 1, -1, 1, -1, 0, 1, -2, 3, -4, 5, -6, 7, -7, 6, -4, 1, 3, -8, 14, -21, 28,
  -34, 38, -40, 38, -31, 18, 2, -29, 62, -99, 139, -178, 211, -232, 234, -210, 154, -62, -70,
  242, -449, 680, -917, 1135, -1303, 1386, -1344, 1136, -725, 85, 794, -1898, 3183, -4571,
  5944, -7142, 7966, -8190, 7574, -5888, 2938, 1398, -7131, 14118, -22021, 30280, -38095,
  44432, -48051, 47572, -41579, 28768, -8138, -20792, 57744, -101444, 149404, -197766,
  241242, -273196, 285913, -271079, 220498, -127048, -14132, 204286, -439600, 709820,
  -997100, 1275292, -1509910, 1659008, -1675218, 1509126, -1114097, 452506, 496811]

def t (n : ℕ) : ℤ := tbl.getD n 0

def cc (m : ℕ) : ℤ := if (List.range (m + 1)).any (fun k => k ^ 3 == m) then 1 else 0

theorem coeffC (m : ℕ) : PowerSeries.coeff m C = cc m := by
  unfold C cc
  rw [PowerSeries.coeff_mk]
  have e : (∃ k : ℕ, k ^ 3 = m) ↔ (List.range (m + 1)).any (fun k => k ^ 3 == m) = true := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, List.mem_range.mpr ?_, by simp [hk]⟩
      have : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
      omega
    · rintro ⟨k, _, hk⟩
      exact ⟨k, by simpa using hk⟩
  by_cases h : ∃ k : ℕ, k ^ 3 = m
  · rw [if_pos h, if_pos (e.mp h)]
  · have h2 : ¬ (List.range (m + 1)).any (fun k => k ^ 3 == m) = true := fun h3 => h (e.mpr h3)
    rw [if_neg h, if_neg h2]

theorem check : ∀ n ∈ Finset.Icc 1 101, t n = - ∑ k ∈ Finset.range n, t k * cc (n - k) := by
  decide +kernel

theorem cc0 : cc 0 = 1 := by decide +kernel

theorem rec_coeff (R : PowerSeries ℤ) (hR : R * C = 1) (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n R = - ∑ k ∈ Finset.range n, PowerSeries.coeff k R * cc (n - k) := by
  have h := congrArg (PowerSeries.coeff n) hR
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one, if_neg (by omega)] at h
  simp only [Finset.sum_range_succ, coeffC, Nat.sub_self, cc0, mul_one] at h
  linarith

theorem agree (R : PowerSeries ℤ) (hR : R * C = 1) :
    ∀ n, n ≤ 101 → PowerSeries.coeff n R = t n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have h := congrArg (PowerSeries.coeff 0) hR
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        PowerSeries.coeff_one, if_pos rfl] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeffC, Nat.sub_self, cc0,
        mul_one] at h
      rw [h]
      decide +kernel
    · rw [rec_coeff R hR n hpos, check n (Finset.mem_Icc.mpr ⟨hpos, hn⟩)]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hk2 := Finset.mem_range.mp hk
      rw [ih k hk2 (by omega)]

theorem key : ∀ n < 102, (Odd (t n) ↔ n ∈ S) := by
  decide +kernel

end OMA.B180597

open OMA.S_mo_180597 OMA.B180597 in
theorem OMA.solution : type_of% @OMA.S_mo_180597.main := by
  refine ⟨⟨PowerSeries.invOfUnit C 1, PowerSeries.invOfUnit_mul C 1 ?_⟩, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeffC, cc0]
    simp
  · intro R hR
    have hA := agree R hR
    refine ⟨?_, ?_⟩
    · have e : (List.range 12).map (fun n => PowerSeries.coeff n R) = (List.range 12).map t :=
        List.map_congr_left (fun n hn => hA n (by rw [List.mem_range] at hn; omega))
      rw [e]
      decide +kernel
    · intro n hn
      rw [hA n hn]
      exact key n (by omega)
