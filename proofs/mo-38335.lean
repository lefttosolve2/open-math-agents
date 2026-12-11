import OMAStatements.S_mo_38335

open OMA.S_mo_38335

open Filter Topology

namespace OMA.P_mo_38335

open Filter Topology

lemma energy_nonneg (k : ℝ) (u : Base) (n : ℤ) : 0 ≤ energy k u n := by
  unfold energy
  have : (0 : ℝ) ≤ 1 + (n : ℝ) ^ 2 := by positivity
  exact mul_nonneg (Real.rpow_nonneg this _) (sq_nonneg _)

noncomputable def trunc (u : Base) (S : Finset ℤ) : Base :=
  ∑ i ∈ S, lp.single 2 i (u i)

lemma trunc_apply (u : Base) (S : Finset ℤ) (n : ℤ) :
    trunc u S n = if n ∈ S then u n else 0 := by
  unfold trunc
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hn; exact absurd h hn
  · apply Finset.sum_eq_zero
    intro b hb
    have : n ≠ b := fun e => h (e ▸ hb)
    simp [this]

lemma energy_trunc_le (k : ℝ) (u : Base) (S : Finset ℤ) (n : ℤ) :
    energy k (trunc u S) n ≤ energy k u n := by
  unfold energy
  rw [trunc_apply]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero]
    have : (0 : ℝ) ≤ 1 + (n : ℝ) ^ 2 := by positivity
    have h1 := Real.rpow_nonneg this k
    nlinarith [sq_nonneg ‖u n‖]

lemma lip_apply (n : ℤ) : Continuous (fun v : Base => v n) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [dist_eq_norm, dist_eq_norm]
  have := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (v - w) n
  simp only [lp.coeFn_sub, Pi.sub_apply] at this
  simpa using this

end OMA.P_mo_38335

open OMA.P_mo_38335 in
theorem OMA.solution : type_of% @OMA.S_mo_38335.main := by
  intro k hk f hf hbound u hu
  obtain ⟨C, hC⟩ := hbound (∑' n, energy k u n)
  have hS : ∀ S : Finset ℤ, ∀ A : Finset ℤ, ∑ n ∈ A, energy k (f (trunc u S)) n ≤ C := by
    intro S
    apply hC
    · apply (S.finite_toSet).subset
      intro n hn
      by_contra h
      apply hn
      simp only [trunc_apply, if_neg (show n ∉ S from h)]
    · intro A
      calc ∑ n ∈ A, energy k (trunc u S) n ≤ ∑ n ∈ A, energy k u n :=
            Finset.sum_le_sum (fun n _ => energy_trunc_le k u S n)
        _ ≤ ∑' n, energy k u n :=
            Summable.sum_le_tsum A (fun i _ => energy_nonneg k u i) hu
  have hT : Tendsto (fun S : Finset ℤ => trunc u S) atTop (𝓝 u) :=
    lp.hasSum_single (by norm_num) u
  have hfT : Tendsto (fun S : Finset ℤ => f (trunc u S)) atTop (𝓝 (f u)) :=
    (hf.tendsto u).comp hT
  show Summable (energy k (f u))
  apply summable_of_sum_le (c := C) (fun n => energy_nonneg k (f u) n)
  intro A
  have hg : Continuous (fun v : Base => ∑ n ∈ A, energy k v n) := by
    unfold energy
    refine continuous_finset_sum A (fun n _ => ?_)
    exact continuous_const.mul (((lip_apply n).norm).pow 2)
  have := (hg.tendsto (f u)).comp hfT
  exact le_of_tendsto' this (fun S => hS S A)
