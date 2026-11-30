import OMAStatements.S_arxiv_1806_08497
import Mathlib

open OMA.S_arxiv_1806_08497

namespace OMA.P_arxiv_1806_08497
open Real

theorem part1 (t l : ℝ) (ht : 0 ≤ t) (h : t = 0 ∨ l < -log (1 - exp (-t))) :
    HasSum (fun k : ℕ => exp (l * (k + 1)) * law t k) (1 + exp (t - l) - exp t)⁻¹ := by
  have hq0 : 0 ≤ 1 - exp (-t) := by
    have : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith
  have hr : exp l * (1 - exp (-t)) < 1 := by
    rcases h with h | h
    · subst h; simp
    · rcases hq0.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · have : l + log (1 - exp (-t)) < 0 := by linarith
        calc exp l * (1 - exp (-t)) = exp (l + log (1 - exp (-t))) := by
              rw [exp_add, exp_log h0]
          _ < 1 := (Real.exp_lt_exp.mpr this).trans_eq Real.exp_zero
  have hr0 : 0 ≤ exp l * (1 - exp (-t)) := mul_nonneg (exp_pos l).le hq0
  have hg := (hasSum_geometric_of_lt_one hr0 hr).mul_left (exp (l - t))
  have e1 : (fun k : ℕ => exp (l * (k + 1)) * law t k) =
      fun k : ℕ => exp (l - t) * (exp l * (1 - exp (-t))) ^ k := by
    funext k
    unfold law
    rw [show l * ((k : ℝ) + 1) = k * l + l by ring, exp_add, exp_nat_mul,
      show l - t = l + -t by ring, exp_add, mul_pow]
    ring
  rw [e1]
  have hval : (1 + exp (t - l) - exp t)⁻¹ = exp (l - t) * (1 - exp l * (1 - exp (-t)))⁻¹ := by
    have ht' : exp (t - l) = exp t / exp l := exp_sub t l
    have hlt : exp (l - t) = exp l / exp t := exp_sub l t
    have hnt : exp (-t) = (exp t)⁻¹ := exp_neg t
    have hpos : 0 < 1 - exp l * (1 - exp (-t)) := by linarith
    rw [ht', hlt]
    rw [hnt] at hpos ⊢
    have a := exp_pos t
    have b := exp_pos l
    have hpos' : 1 - exp l * (1 - (exp t)⁻¹) ≠ 0 := hpos.ne'
    have hden : 1 + exp t / exp l - exp t ≠ 0 := by
      have : 1 + exp t / exp l - exp t = (exp t / exp l) * (1 - exp l * (1 - (exp t)⁻¹)) := by
        field_simp
        ring
      rw [this]
      positivity
    field_simp
    ring
  rw [hval]
  exact hg

theorem part2 : ∃ C : ℝ, ∀ m : ℕ, ∃ s : ℝ, HasSum (fun k : ℕ => law 2 (m + k)) s ∧
    s ≤ C * exp (-(-log (1 - exp (-2)) / 2) * (m + 1)) := by
  have hq1 : 1 - exp (-2 : ℝ) < 1 := by have := exp_pos (-2 : ℝ); linarith
  have hq0 : 0 < 1 - exp (-2 : ℝ) := by
    have : exp (-2 : ℝ) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hlog : log (1 - exp (-2 : ℝ)) < 0 := log_neg hq0 hq1
  refine ⟨exp (-log (1 - exp (-2)) / 2), fun m => ⟨(1 - exp (-2 : ℝ)) ^ m, ?_, ?_⟩⟩
  · have hg := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left (exp (-2 : ℝ) * (1 - exp (-2 : ℝ)) ^ m)
    have e1 : (fun k : ℕ => law 2 (m + k)) =
        fun k : ℕ => exp (-2 : ℝ) * (1 - exp (-2 : ℝ)) ^ m * (1 - exp (-2 : ℝ)) ^ k := by
      funext k
      unfold law
      rw [pow_add]
      ring
    rw [e1]
    have hval : exp (-2 : ℝ) * (1 - exp (-2 : ℝ)) ^ m * (1 - (1 - exp (-2 : ℝ)))⁻¹ =
        (1 - exp (-2 : ℝ)) ^ m := by
      have : exp (-2 : ℝ) ≠ 0 := (exp_pos _).ne'
      rw [sub_sub_cancel]
      field_simp
    rw [hval] at hg
    exact hg
  · rw [← exp_add]
    have : (1 - exp (-2 : ℝ)) ^ m = exp (m * log (1 - exp (-2 : ℝ))) := by
      rw [exp_nat_mul, exp_log hq0]
    rw [this]
    apply exp_le_exp.mpr
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith

end OMA.P_arxiv_1806_08497

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_08497.main :=
  ⟨fun t l ht _ h => OMA.P_arxiv_1806_08497.part1 t l ht h, OMA.P_arxiv_1806_08497.part2⟩
