import OMAStatements.S_mo_266357
import Mathlib

/-!
For s > 1 the best rank one approximation of diag(s, 1) is forced to be diag(s, 0), and the
best one of diag(1, s) is diag(0, s). Letting s tend to 1, continuity of F at the identity
would give (F 1) 0 0 = 1 and (F 1) 0 0 = 0 at the same time.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_266357.main := by
  intro F hF hd
  have hA : ∀ s : ℝ, 1 < s → (F !![s, 0; 0, 1]) 0 0 = s := by
    intro s hs
    obtain ⟨hdet, hmin⟩ := hF !![s, 0; 0, 1]
    have h1 := hmin !![s, 0; 0, 0] (by rw [Matrix.det_fin_two_of]; ring)
    rw [Matrix.det_fin_two] at hdet
    simp [OMA.S_mo_266357.errorSq] at h1
    generalize F !![s, 0; 0, 1] = X at hdet h1 ⊢
    have hd1 : X 1 1 ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith [sq_nonneg (X 0 1 - X 1 0), sq_nonneg (s - X 0 0 - X 1 1),
        mul_pos (sub_pos.2 hs) hc]
    have hd2 : 0 ≤ X 1 1 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith [sq_nonneg (X 0 1 + X 1 0), sq_nonneg (s - X 0 0 + X 1 1),
        mul_pos (by linarith : (0 : ℝ) < s + 1) (neg_pos.2 hc)]
    have hd0 : X 1 1 = 0 := le_antisymm hd1 hd2
    rw [hd0] at h1
    have h3 : (s - X 0 0) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (X 0 1), sq_nonneg (X 1 0)]) (sq_nonneg _)
    have h4 := (pow_eq_zero_iff (n := 2) (by norm_num)).1 h3
    linarith
  have hB : ∀ s : ℝ, 1 < s → (F !![1, 0; 0, s]) 0 0 = 0 := by
    intro s hs
    obtain ⟨hdet, hmin⟩ := hF !![1, 0; 0, s]
    have h1 := hmin !![0, 0; 0, s] (by rw [Matrix.det_fin_two_of]; ring)
    rw [Matrix.det_fin_two] at hdet
    simp [OMA.S_mo_266357.errorSq] at h1
    generalize F !![1, 0; 0, s] = X at hdet h1 ⊢
    have ha1 : X 0 0 ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith [sq_nonneg (X 0 1 - X 1 0), sq_nonneg (s - X 1 1 - X 0 0),
        mul_pos (sub_pos.2 hs) hc]
    have ha2 : 0 ≤ X 0 0 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith [sq_nonneg (X 0 1 + X 1 0), sq_nonneg (s - X 1 1 + X 0 0),
        mul_pos (by linarith : (0 : ℝ) < s + 1) (neg_pos.2 hc)]
    exact le_antisymm ha1 ha2
  have hcont : ContinuousAt (fun M : Matrix (Fin 2) (Fin 2) ℝ => F M 0 0) 1 :=
    (Continuous.matrix_elem continuous_id 0 0).continuousAt.comp hd.continuousAt
  have hu : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
    rwa [add_zero] at h
  have hu1 : ∀ n : ℕ, 1 < 1 + 1 / ((n : ℝ) + 1) := fun n =>
    lt_add_of_pos_right 1 (by positivity)
  have hY : Tendsto (fun n : ℕ => !![1 + 1 / ((n : ℝ) + 1), 0; 0, 1]) atTop
      (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [Matrix.one_fin_two]
    refine tendsto_pi_nhds.2 (fun i => tendsto_pi_nhds.2 (fun j => ?_))
    fin_cases i <;> fin_cases j
    · simpa using hu
    · simp
    · simp
    · simp
  have hY' : Tendsto (fun n : ℕ => !![1, 0; 0, 1 + 1 / ((n : ℝ) + 1)]) atTop
      (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [Matrix.one_fin_two]
    refine tendsto_pi_nhds.2 (fun i => tendsto_pi_nhds.2 (fun j => ?_))
    fin_cases i <;> fin_cases j
    · simp
    · simp
    · simp
    · simpa using hu
  have e1 : (fun M : Matrix (Fin 2) (Fin 2) ℝ => F M 0 0) ∘
      (fun n : ℕ => !![1 + 1 / ((n : ℝ) + 1), 0; 0, 1]) =
      fun n : ℕ => 1 + 1 / ((n : ℝ) + 1) := funext fun n => hA _ (hu1 n)
  have e2 : (fun M : Matrix (Fin 2) (Fin 2) ℝ => F M 0 0) ∘
      (fun n : ℕ => !![1, 0; 0, 1 + 1 / ((n : ℝ) + 1)]) =
      fun _ : ℕ => (0 : ℝ) := funext fun n => hB _ (hu1 n)
  have t1 := hcont.tendsto.comp hY
  have t2 := hcont.tendsto.comp hY'
  rw [e1] at t1
  rw [e2] at t2
  have v1 := tendsto_nhds_unique t1 hu
  have v2 := tendsto_nhds_unique t2 tendsto_const_nhds
  linarith
