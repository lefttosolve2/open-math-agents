import OMAStatements.S_mo_207082

namespace OMA.X_mo_207082

open OMA.S_mo_207082 Finset Filter
open scoped Topology

private def energy {d : ℕ} (x : Fin d → ℤ) : ℝ := ∑ i, ((x i : ℤ) : ℝ) ^ 2

private theorem energy_step {d : ℕ} (x : Fin d → ℤ) (i : Fin d) (b : Bool) :
    energy (x + step (i, b)) = energy x + 2 * (x i : ℝ) * (if b then 1 else -1) + 1 := by
  have hdiff : energy (x + step (i, b)) - energy x =
      ((x i : ℝ) + (if b then 1 else -1)) ^ 2 - (x i : ℝ) ^ 2 := by
    unfold energy
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · cases b <;> simp [step]
    · intro j _ hj
      simp [step, hj]
    · simp
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hdiff ⊢ <;> linear_combination hdiff

private theorem drift {d : ℕ} (x : Fin d → ℤ) :
    (∑ s : Fin d × Bool, energy (x + step s)) = (2 * (d : ℝ)) * (energy x + 1) := by
  rw [Fintype.sum_prod_type]
  simp only [energy_step, Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
  calc
    _ = ∑ i : Fin d, 2 * (energy x + 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem bounded_energy {d N : ℕ} (x : Fin d → ℤ)
    (hx : ∀ i, |x i| ≤ (N : ℤ) + 1) :
    energy x ≤ (d : ℝ) * ((N : ℝ) + 1) ^ 2 := by
  unfold energy
  calc
    _ ≤ ∑ _ : Fin d, ((N : ℝ) + 1) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← sq_abs ((x i : ℤ) : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hx i) _
    _ = _ := by simp [nsmul_eq_mul]

private theorem escaped_energy {d N : ℕ} (x : Fin d → ℤ) (hx : ¬ inBox d N x) :
    ((N : ℝ) + 1) ^ 2 ≤ energy x := by
  change ¬ (∀ i, |x i| ≤ (N : ℤ)) at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  have h : (N : ℤ) + 1 ≤ |x i| := by omega
  unfold energy
  calc
    _ ≤ |(x i : ℝ)| ^ 2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _
    _ = (x i : ℝ) ^ 2 := sq_abs _
    _ ≤ _ := Finset.single_le_sum (f := fun j : Fin d => (x j : ℝ) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)

private theorem step_bound {d : ℕ} (s : Fin d × Bool) (j : Fin d) : |step s j| ≤ 1 := by
  obtain ⟨i, b⟩ := s
  cases b <;> by_cases h : j = i <;> simp [step, h]

set_option maxHeartbeats 2600000 in
private theorem exit_bounds (d N : ℕ) (hd : 1 ≤ d) :
    Summable (fun n => surv d N n 0) ∧
      ((N : ℝ) + 1) ^ 2 ≤ expectedExitTime d N ∧
      expectedExitTime d N ≤ (d : ℝ) * ((N : ℝ) + 1) ^ 2 := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let W := Fin d → ℤ
  let V (n : ℕ) (x : W) := ∑ j ∈ range n, surv d N j x
  let β := ((N : ℝ) + 1) ^ 2
  let cov (M : ℝ) (x : W) := if inBox d N x then M - energy x else 0
  let F := cov ((d : ℝ) * β)
  let G := cov β
  let A (f : W → ℝ) (x : W) :=
    (1 / (2 * (d : ℝ))) * ∑ s : Fin d × Bool, f (x + step s)
  have hAmono (f g : W → ℝ) (x : W) (h : ∀ s, f (x + step s) ≤ g (x + step s)) :
      A f x ≤ A g x := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => h s)) (by positivity)
  have hAadd (f g : W → ℝ) (x : W) : A (fun y => f y + β * g y) x =
      A f x + β * A g x := by
    simp only [A, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hAenergy (M : ℝ) (x : W) : A (fun y => M - energy y) x = M - energy x - 1 := by
    simp only [A, sum_sub_distrib, drift, sum_const, card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hdR.ne']
    ring
  have hstep (n : ℕ) (x : W) (hx : inBox d N x) :
      surv d N (n + 1) x = A (surv d N n) x := by simp [surv, A, hx]
  have hzero (n : ℕ) (x : W) (hx : ¬ inBox d N x) :
      surv d N n x = 0 := by cases n <;> simp [surv, hx]
  have hV (n : ℕ) (x : W) (hx : inBox d N x) : V (n + 1) x = 1 + A (V n) x := by
    simp only [V, sum_range_succ', surv, if_pos hx, A, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    ring
  have hVzero (n : ℕ) (x : W) (hx : ¬ inBox d N x) : V n x = 0 := by simp [V, hzero _ _ hx]
  have hpos (n : ℕ) (x : W) : 0 ≤ surv d N n x := by
    induction n generalizing x with
    | zero =>
      simp only [surv]
      split <;> norm_num
    | succ n ih =>
      by_cases h : inBox d N x
      · simp only [hstep n x h, A]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => ih _)
      · rw [hzero _ _ h]
  have hF (x : W) (hx : inBox d N x) : 1 + A F x ≤ F x := by
    have hm : A F x ≤ A (fun y => (d : ℝ) * β - energy y) x := by
      refine hAmono F (fun y => (d : ℝ) * β - energy y) x ?_
      intro s
      by_cases hs : inBox d N (x + step s)
      · simp only [F, cov, if_pos hs, le_refl]
      · have hb : energy (x + step s) ≤ (d : ℝ) * β :=
          bounded_energy _ (fun i => (abs_add_le _ _).trans (add_le_add (hx i) (step_bound s i)))
        simpa [F, cov, hs] using sub_nonneg.mpr hb
    rw [hAenergy] at hm
    simp only [F, cov, if_pos hx]
    linarith
  have hG (x : W) (hx : inBox d N x) : G x ≤ 1 + A G x := by
    have hm : A (fun y => β - energy y) x ≤ A G x := by
      refine hAmono (fun y => β - energy y) G x ?_
      intro s
      by_cases hs : inBox d N (x + step s)
      · simp only [G, cov, if_pos hs, le_refl]
      · simpa [G, cov, hs] using sub_nonpos.mpr (escaped_energy _ hs)
    rw [hAenergy] at hm
    simp only [G, cov, if_pos hx]
    linarith
  have hUp (n : ℕ) (x : W) : V n x ≤ F x := by
    induction n generalizing x with
    | zero =>
      by_cases hx : inBox d N x
      · simp only [V, sum_range_zero, F, cov, if_pos hx]
        exact sub_nonneg.mpr (bounded_energy _ fun i => (hx i).trans (by omega))
      · simp [V, F, cov, hx]
    | succ n ih =>
      by_cases hx : inBox d N x
      · rw [hV n x hx]
        exact (add_le_add_right (hAmono _ _ _ (fun s => ih _)) 1).trans (hF x hx)
      · rw [hVzero _ _ hx]
        simp [F, cov, hx]
  have hLow (n : ℕ) (x : W) : G x ≤ V n x + β * surv d N n x := by
    induction n generalizing x with
    | zero =>
      by_cases hx : inBox d N x
      · simp only [V, sum_range_zero, G, cov, if_pos hx, surv, mul_one, zero_add]
        exact sub_le_self _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
      · simp [V, G, cov, surv, hx]
    | succ n ih =>
      by_cases hx : inBox d N x
      · rw [hV n x hx, hstep n x hx, add_assoc, ← hAadd]
        exact (hG x hx).trans (add_le_add_right
          (hAmono G (fun y => V n y + β * surv d N n y) x (fun s => ih _)) 1)
      · rw [hVzero _ _ hx, hzero _ _ hx]
        simp [G, cov, hx]
  have hb0 : inBox d N (0 : W) := by
    intro j
    change |(0 : ℤ)| ≤ (N : ℤ)
    simp
  have henergy0 : energy (0 : W) = 0 := by
    unfold energy
    apply Finset.sum_eq_zero
    intro i _
    change ((0 : ℤ) : ℝ) ^ 2 = 0
    norm_num
  have hF0 : F 0 = (d : ℝ) * β := by simp [F, cov, hb0, henergy0]
  have hG0 : G 0 = β := by simp [G, cov, hb0, henergy0]
  have hs : Summable (fun n => surv d N n 0) :=
    summable_of_sum_range_le (fun n => hpos n 0) (fun n => (hUp n 0).trans_eq hF0)
  have ht : Tendsto (fun n => V n 0) atTop (𝓝 (expectedExitTime d N)) :=
    hs.tendsto_sum_tsum_nat
  have hT : Tendsto (fun n => V n 0 + β * surv d N n 0) atTop (𝓝 (expectedExitTime d N)) := by
    simpa using ht.add (hs.tendsto_atTop_zero.const_mul β)
  refine ⟨hs, ge_of_tendsto' hT ?_, le_of_tendsto' ht fun n => (hUp n 0).trans_eq hF0⟩
  intro n
  have hl := hLow n 0
  rw [hG0] at hl
  exact hl

end OMA.X_mo_207082

open OMA.S_mo_207082 OMA.X_mo_207082 Filter Asymptotics in
set_option maxHeartbeats 1100000 in
theorem OMA.solution : type_of% @OMA.S_mo_207082.main := by
  intro d hd
  refine ⟨fun N => (exit_bounds d N hd).1, ?_⟩
  have hnon (N : ℕ) : 0 ≤ expectedExitTime d N := (sq_nonneg _).trans (exit_bounds d N hd).2.1
  constructor
  · apply IsBigO.of_bound (4 * (d : ℝ))
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Real.norm_of_nonneg (hnon N), Real.norm_of_nonneg (sq_nonneg _)]
    have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsq : ((N : ℝ) + 1) ^ 2 ≤ (2 * (N : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ (d : ℝ) * ((N : ℝ) + 1) ^ 2 := (exit_bounds d N hd).2.2
      _ ≤ (d : ℝ) * (2 * (N : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
      _ = _ := by ring
  · apply IsBigO.of_bound' (Eventually.of_forall fun N => ?_)
    rw [Real.norm_of_nonneg (hnon N), Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith : (N : ℝ) ≤ (N : ℝ) + 1) _).trans
      (exit_bounds d N hd).2.1
