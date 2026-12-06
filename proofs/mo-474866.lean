import OMAStatements.S_mo_474866
import Mathlib

open OMA.S_mo_474866
open Matrix
open scoped Matrix.Norms.Operator

private def zeroCoeff (n : ℕ) : Coeff n := ⟨0, fun _ _ => rfl⟩

private def scaleCoeff {n : ℕ} (c : ℝ) (a : Coeff n) : Coeff n :=
  ⟨c • a.val, fun i j => by simp [a.prop i j]⟩

private lemma lower_zero (n : ℕ) : lower (zeroCoeff n) = 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [lower, zeroCoeff]

private lemma upper_zero (n : ℕ) : upper (zeroCoeff n) = 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [upper, zeroCoeff]

private lemma lower_scale {n : ℕ} (c : ℝ) (a : Coeff n) :
    lower (scaleCoeff c a) = c • lower a := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [lower, scaleCoeff]

private lemma upper_scale {n : ℕ} (c : ℝ) (b : Coeff n) :
    upper (scaleCoeff c b) = c • upper b := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [upper, scaleCoeff]

private lemma exp_pow_nat {n : ℕ} (N : ℕ) (X : Big n) :
    (NormedSpace.exp X) ^ N = NormedSpace.exp ((N : ℝ) • X) := by
  induction N with
  | zero => simp [NormedSpace.exp_zero]
  | succ k ih =>
    have hadd : NormedSpace.exp ((k : ℝ) • X + X) =
        NormedSpace.exp ((k : ℝ) • X) * NormedSpace.exp X :=
      NormedSpace.exp_add_of_commute (Commute.smul_left (Commute.refl X) (k : ℝ))
    rw [pow_succ, ih, ← hadd, Nat.cast_succ, add_smul, one_smul]

private lemma exists_nat_inv_norm_lt {n : ℕ} (X : Big n) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ‖((N : ℝ)⁻¹) • X‖ < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (‖X‖ / ε)
  have hNpos_real : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (norm_nonneg X) hε.le) hN
  have hNpos : 0 < N := Nat.cast_pos.mp hNpos_real
  refine ⟨N, hNpos, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos_real), inv_mul_lt_iff₀ hNpos_real]
  exact (div_lt_iff₀ hε).mp hN

private lemma refine_pair {n : ℕ} (h ε : ℝ) (hε : 0 < ε) (p : Pair n) :
    ∃ K : List (Pair n),
      word h K = NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2) ∧
      ∀ q ∈ K, ‖lower q.1‖ < ε ∧ ‖upper q.2‖ < ε := by
  obtain ⟨N, hN, hNnorm⟩ := exists_nat_inv_norm_lt (lower p.1) hε
  obtain ⟨M, hM, hMnorm⟩ := exists_nat_inv_norm_lt (upper p.2) hε
  let K1 : List (Pair n) := List.replicate N (scaleCoeff ((N : ℝ)⁻¹) p.1, zeroCoeff n)
  let K2 : List (Pair n) := List.replicate M (zeroCoeff n, scaleCoeff ((M : ℝ)⁻¹) p.2)
  refine ⟨K1 ++ K2, ?_, ?_⟩
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have h1 : word h K1 = NormedSpace.exp (h • lower p.1) := by
      simp only [word, K1, List.map_replicate, List.prod_replicate, upper_zero, smul_zero,
        NormedSpace.exp_zero, mul_one, lower_scale, exp_pow_nat]
      congr 1
      rw [smul_smul, smul_smul]
      congr 1
      field_simp [hNne]
    have h2 : word h K2 = NormedSpace.exp (h • upper p.2) := by
      simp only [word, K2, List.map_replicate, List.prod_replicate, lower_zero, smul_zero,
        NormedSpace.exp_zero, one_mul, upper_scale, exp_pow_nat]
      congr 1
      rw [smul_smul, smul_smul]
      congr 1
      field_simp [hMne]
    simp only [word, List.map_append, List.prod_append] at h1 h2 ⊢
    rw [← h1, ← h2]
  · intro q hq
    simp only [List.mem_append, List.mem_replicate, K1, K2] at hq
    rcases hq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · refine ⟨?_, ?_⟩
      · simpa [lower_scale] using hNnorm
      · simpa [upper_zero] using hε
    · refine ⟨?_, ?_⟩
      · simpa [lower_zero] using hε
      · simpa [upper_scale] using hMnorm

private lemma refine_list {n : ℕ} (h ε : ℝ) (hε : 0 < ε) (L : List (Pair n)) :
    ∃ K : List (Pair n), word h K = word h L ∧ ∀ q ∈ K, ‖lower q.1‖ < ε ∧ ‖upper q.2‖ < ε := by
  induction L with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons p ps ih =>
    obtain ⟨Kp, hKp, hKp_norm⟩ := refine_pair h ε hε p
    obtain ⟨Kps, hKps, hKps_norm⟩ := ih
    refine ⟨Kp ++ Kps, ?_, ?_⟩
    · simp only [word, List.map_cons, List.prod_cons, List.map_append, List.prod_append] at hKp hKps ⊢
      rw [hKp, hKps]
    · intro q hq
      rcases List.mem_append.mp hq with hq1 | hq2
      · exact hKp_norm q hq1
      · exact hKps_norm q hq2

theorem OMA.solution : type_of% @OMA.S_mo_474866.main := by
  intro n _ A B C h _ _ L hf ε hε
  obtain ⟨K, hK, hKnorm⟩ := refine_list h ε hε L
  exact ⟨K, hK.trans hf, hKnorm⟩
