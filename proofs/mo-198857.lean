import OMAStatements.S_mo_198857
import Mathlib

open OMA.S_mo_198857 Finset

theorem OMA.solution : type_of% @OMA.S_mo_198857.main := by
  classical
  intro b N hb p hp hs
  dsimp only
  let u : ℝ := 1 / b
  change expectedMissed N p = (∑ i, (1 - p i) ^ N) ∧
    |expectedMissed N p - b * (1 - u) ^ N| ≤ 2 * N * ((∑ i, |p i - u|) / 2)
  have hmissing : expectedMissed N p = (∑ i, (1 - p i) ^ N) := by
    unfold expectedMissed
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    have hfilter : (univ.filter fun x : Fin N → Fin b => ∀ j, x j ≠ i) =
        Fintype.piFinset (fun _ : Fin N => univ.erase i) := by
      ext x
      simp
    rw [hfilter, ← sum_pow', sum_erase_eq_sub (mem_univ i), hs]
  refine ⟨hmissing, ?_⟩
  rw [hmissing]
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_one (by exact_mod_cast hb)).mpr (by exact_mod_cast hb)
  have hp1 (i : Fin b) : p i ≤ 1 :=
    hs ▸ single_le_sum (f := p) (fun j _ => hp j) (mem_univ i)
  have hconst : (∑ _ : Fin b, (1 - u) ^ N) = (b : ℝ) * (1 - u) ^ N := by simp
  rw [← hconst, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin b, |(1 - p i) ^ N - (1 - u) ^ N| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin b, (N : ℝ) * |p i - u| := by
      apply sum_le_sum
      intro i _
      have hbase : max |1 - p i| |1 - u| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hp1 i)), abs_of_nonneg (sub_nonneg.mpr hu1)]
        exact max_le (by linarith [hp i]) (by linarith)
      have hpow : max |1 - p i| |1 - u| ^ (N - 1) ≤ 1 :=
        pow_le_one₀ ((abs_nonneg _).trans (le_max_left _ _)) hbase
      calc
        _ ≤ |(1 - p i) - (1 - u)| * N * max |1 - p i| |1 - u| ^ (N - 1) :=
          abs_pow_sub_pow_le (1 - p i) (1 - u) N
        _ ≤ |(1 - p i) - (1 - u)| * N := mul_le_of_le_one_right (by positivity) hpow
        _ = _ := by
          rw [show 1 - p i - (1 - u) = u - p i by ring, abs_sub_comm (u : ℝ), mul_comm]
    _ = _ := by rw [← mul_sum]; ring
