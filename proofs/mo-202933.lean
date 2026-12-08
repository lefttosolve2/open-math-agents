import OMAStatements.S_mo_202933
import Mathlib

-- Problem: mo-202933
-- Upstream: https://mathoverflow.net/questions/202933
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux202933
open OMA.S_mo_202933

noncomputable def P : Fin 2 → Fin 2 → ℝ := ![![106/625, 119/625], ![119/625, 281/625]]

noncomputable def M (p : ℝ) : ℝ := (9/25 + 16/25 * (9/16 : ℝ) ^ p) ^ (1 / p)

lemma rowP : (fun x => ∑ y, P x y) = ![9/25, 16/25] := by
  funext x; fin_cases x <;> simp [P, Fin.sum_univ_two] <;> norm_num

lemma colP : (fun y => ∑ x, P x y) = ![9/25, 16/25] := by
  funext x; fin_cases x <;> simp [P, Fin.sum_univ_two] <;> norm_num

lemma M_pos (p : ℝ) : 0 < M p := by
  unfold M; apply Real.rpow_pos_of_pos; positivity

lemma pn (f : Fin 2 → ℝ) (hf : ∑ x, (![9/25, 16/25] : Fin 2 → ℝ) x * f x = 0) (p : ℝ)
    (hp : 0 < p) : pnorm ![9/25, 16/25] f p = |f 0| * M p := by
  simp [Fin.sum_univ_two] at hf
  have h1 : f 1 = -(9/16) * f 0 := by linarith
  unfold pnorm M
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h1]
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have : (9/25 : ℝ) * |f 0| ^ p + 16/25 * (|-(9/16:ℝ)| ^ p * |f 0| ^ p)
      = |f 0| ^ p * (9/25 + 16/25 * (9/16:ℝ) ^ p) := by
    rw [abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 9/16)]; ring
  rw [this, Real.mul_rpow (by positivity) (by positivity), one_div,
    Real.rpow_rpow_inv (abs_nonneg _) hp.ne']

lemma rho_eq (p : ℝ) (hp : 1 < p) : rho P p = (25/256) / (M p * M (p/(p-1))) := by
  have hq : 0 < p/(p-1) := div_pos (by linarith) (by linarith)
  have hp0 : 0 < p := by linarith
  have hMp := M_pos p
  have hMq := M_pos (p/(p-1))
  unfold rho
  have hr : ∀ x, ∑ y, P x y = (![9/25, 16/25] : Fin 2 → ℝ) x := fun x => congrFun rowP x
  have hc : ∀ y, ∑ x, P x y = (![9/25, 16/25] : Fin 2 → ℝ) y := fun y => congrFun colP y
  simp only [hr, hc]
  have he : ∑ x, (![9/25, 16/25] : Fin 2 → ℝ) x * (![1, -(9/16)] : Fin 2 → ℝ) x = 0 := by
    simp [Fin.sum_univ_two]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨![1, -(9/16)], ![1, -(9/16)], he, he, ?_, ?_, ?_⟩
    · rw [pn _ he p hp0]; simp; exact hMp.ne'
    · rw [pn _ he _ hq]; simp; exact hMq.ne'
    · rw [pn _ he p hp0, pn _ he _ hq]; simp [P, Fin.sum_univ_two]; norm_num
  · rintro r ⟨f, g, hf, hg, hfn, hgn, rfl⟩
    rw [pn f hf p hp0] at hfn ⊢
    rw [pn g hg _ hq] at hgn ⊢
    have hnum : ∑ x, ∑ y, P x y * f x * g y = 25/256 * (f 0 * g 0) := by
      simp [Fin.sum_univ_two] at hf hg
      have h1 : f 1 = -(9/16) * f 0 := by linarith
      have h2 : g 1 = -(9/16) * g 0 := by linarith
      simp [Fin.sum_univ_two, P, h1, h2]; ring
    rw [hnum]
    have ha : 0 < |f 0| := by
      rcases (abs_nonneg (f 0)).lt_or_eq with h | h
      · exact h
      · exfalso; apply hfn; rw [← h]; ring
    have hb : 0 < |g 0| := by
      rcases (abs_nonneg (g 0)).lt_or_eq with h | h
      · exact h
      · exfalso; apply hgn; rw [← h]; ring
    have key : f 0 * g 0 ≤ |f 0| * |g 0| := by rw [← abs_mul]; exact le_abs_self _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right key (mul_pos hMp hMq).le]

lemma M2 : M 2 * M 2 = 9/16 := by
  unfold M
  rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma r32 : (9/16 : ℝ) ^ (3/2 : ℝ) = 27/64 := by
  rw [show (9/16 : ℝ) = (3/4) ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma M32 : M (3/2) ^ 3 = (63/100) ^ 2 := by
  unfold M
  rw [r32, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma M3 : M 3 ^ 3 = 3033/6400 := by
  unfold M
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma key : M 2 * M 2 < M 3 * M (3/2) := by
  rw [M2]
  by_contra h
  push Not at h
  have h3 := pow_le_pow_left₀ (by have := M_pos 3; have := M_pos (3/2); positivity) h 3
  rw [mul_pow, M3, M32] at h3
  norm_num at h3

end OMA.Aux202933

open OMA.Aux202933 in
theorem OMA.solution : type_of% @OMA.S_mo_202933.main := by
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro x y; fin_cases x <;> fin_cases y <;> simp [P] <;> norm_num
  · simp [P, Fin.sum_univ_two]; norm_num
  · intro hmono
    have h := hmono (show (2:ℝ) ∈ Set.Ioi 1 by norm_num) (show (3:ℝ) ∈ Set.Ioi 1 by norm_num)
      (by norm_num)
    rw [rho_eq 2 (by norm_num), rho_eq 3 (by norm_num),
      show (2:ℝ)/(2-1) = 2 by norm_num, show (3:ℝ)/(3-1) = 3/2 by norm_num] at h
    have := div_lt_div_of_pos_left (show (0:ℝ) < 25/256 by norm_num)
      (by have := M_pos 2; positivity) key
    linarith
  · intro hanti
    have h := hanti (show (3/2:ℝ) ∈ Set.Ioi 1 by norm_num) (show (2:ℝ) ∈ Set.Ioi 1 by norm_num)
      (by norm_num)
    rw [rho_eq 2 (by norm_num), rho_eq (3/2) (by norm_num),
      show (2:ℝ)/(2-1) = 2 by norm_num, show (3/2:ℝ)/(3/2-1) = 3 by norm_num] at h
    have := div_lt_div_of_pos_left (show (0:ℝ) < 25/256 by norm_num)
      (by have := M_pos 2; positivity) key
    rw [mul_comm (M 3)] at this
    linarith
