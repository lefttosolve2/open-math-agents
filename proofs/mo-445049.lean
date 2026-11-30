import OMAStatements.S_mo_445049
import Mathlib

open OMA.S_mo_445049
open scoped ENNReal NNReal

lemma OMA.outQ (n : ℕ) (y : Fin (n + 1)) :
    output (fun _ : Fin (n + 1) => 1 / ((n : ℝ) + 1))
      (fun x y : Fin (n + 1) => if x = y then (1 : ℝ) else 0) y = 1 / ((n : ℝ) + 1) := by
  unfold output
  rw [tsum_fintype]
  simp

lemma OMA.outP (n : ℕ) (y : Fin (n + 1)) :
    output (fun x : Fin (n + 1) => if x = 0 then (1 : ℝ) else 0)
      (fun x y : Fin (n + 1) => if x = y then (1 : ℝ) else 0) y = if (0 : Fin (n + 1)) = y then 1 else 0 := by
  unfold output
  rw [tsum_fintype]
  simp [eq_comm]

lemma OMA.miQ (n : ℕ) :
    mutualInformation (fun _ : Fin (n + 1) => 1 / ((n : ℝ) + 1))
      (fun x y : Fin (n + 1) => if x = y then (1 : ℝ) else 0) = ENNReal.ofReal (Real.log ((n : ℝ) + 1)) := by
  unfold mutualInformation
  rw [if_pos Summable.of_finite, tsum_fintype, Fintype.sum_prod_type]
  congr 1
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ∀ x : Fin (n + 1), ∑ y : Fin (n + 1),
      informationTerm (fun _ : Fin (n + 1) => 1 / ((n : ℝ) + 1))
        (fun x y : Fin (n + 1) => if x = y then (1 : ℝ) else 0) (x, y)
        = 1 / ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) := by
    intro x
    rw [Finset.sum_eq_single x]
    · unfold informationTerm
      rw [OMA.outQ]
      simp [Real.log_inv]
    · intro b _ hb
      unfold informationTerm
      simp [Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ x) h
  rw [Finset.sum_congr rfl (fun x _ => h1 x)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

lemma OMA.miP (n : ℕ) :
    mutualInformation (fun x : Fin (n + 1) => if x = 0 then (1 : ℝ) else 0)
      (fun x y : Fin (n + 1) => if x = y then (1 : ℝ) else 0) = 0 := by
  unfold mutualInformation
  rw [if_pos Summable.of_finite, tsum_fintype]
  have h0 : ∀ z : Fin (n + 1) × Fin (n + 1),
      informationTerm (fun x : Fin (n + 1) => if x = 0 then (1 : ℝ) else 0)
        (fun x y : Fin (n + 1) => if x = y then (1 : ℝ) else 0) z = 0 := by
    rintro ⟨x, y⟩
    unfold informationTerm
    rw [OMA.outP]
    by_cases hx : x = 0
    · by_cases hy : x = y
      · subst hx
        subst hy
        simp
      · simp [hy]
    · simp [hx]
  simp [h0]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445049.main) := by
  intro h
  obtain ⟨B, hB⟩ := h 2 (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp B)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have key := hB (Fin (n + 1)) (Fin (n + 1)) (fun x => if x = 0 then (1 : ℝ) else 0)
    (fun _ => 1 / ((n : ℝ) + 1)) (fun x y => if x = y then (1 : ℝ) else 0) ?_ ?_ ?_ ?_
  · rw [OMA.miP, OMA.miQ, zero_add] at key
    have h2 : Real.log ((n : ℝ) + 1) ≤ B := by
      have := ENNReal.toReal_mono ENNReal.coe_ne_top key
      rw [ENNReal.toReal_ofReal (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))] at this
      simpa using this
    have h3 : (n : ℝ) + 1 ≤ Real.exp B := by
      calc (n : ℝ) + 1 = Real.exp (Real.log ((n : ℝ) + 1)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp B := Real.exp_le_exp.2 h2
    linarith
  · refine ⟨fun x => by dsimp only; split_ifs <;> norm_num, ?_⟩
    have := hasSum_fintype (fun x : Fin (n + 1) => if x = 0 then (1 : ℝ) else 0)
    simpa using this
  · refine ⟨fun x => by positivity, ?_⟩
    have := hasSum_fintype (fun _ : Fin (n + 1) => 1 / ((n : ℝ) + 1))
    have e : ∑ _b : Fin (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    rwa [e] at this
  · intro x
    refine ⟨fun y => by dsimp only; split_ifs <;> norm_num, ?_⟩
    have := hasSum_fintype (fun y : Fin (n + 1) => if x = y then (1 : ℝ) else 0)
    simpa using this
  · rw [tsum_fintype]
    have hle : ∑ x : Fin (n + 1), |(if x = 0 then (1 : ℝ) else 0) - 1 / ((n : ℝ) + 1)| ≤ 2 := by
      calc ∑ x : Fin (n + 1), |(if x = 0 then (1 : ℝ) else 0) - 1 / ((n : ℝ) + 1)|
          ≤ ∑ x : Fin (n + 1), ((if x = 0 then (1 : ℝ) else 0) + 1 / ((n : ℝ) + 1)) := by
            apply Finset.sum_le_sum
            intro x _
            have hq : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
            have hp : (0 : ℝ) ≤ (if x = 0 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            rw [abs_le]
            constructor <;> linarith
        _ = 2 := by
            rw [Finset.sum_add_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Finset.sum_ite_eq', Finset.mem_univ, if_true]
            push_cast
            field_simp
            norm_num
    linarith
