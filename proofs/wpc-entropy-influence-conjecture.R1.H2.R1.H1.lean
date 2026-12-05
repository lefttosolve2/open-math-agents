import OMAReductions.R_wpc_entropy_influence_conjecture_R1_H2_R1

-- Step wpc-entropy-influence-conjecture.R1.H2.R1.H1: hypothesis H1 of reduction wpc-entropy-influence-conjecture.R1.H2.R1
-- Credit: @ryanchard
-- Bridge: the levels S = ∅ and S = univ are singletons, so their terms vanish; logb 2 is
-- log / log 2, so C := K / log 2 works for n ≥ 2, and for n ≤ 1 the sum is empty while the
-- total influence is nonnegative.

namespace OMAAuxWpc

lemma filter_extremal {n : ℕ} (S : Finset (Fin n)) (hS : ¬ (1 ≤ S.card ∧ S.card < n)) :
    Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card) = {S} := by
  have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [Finset.card_eq_zero] at h0
    subst h0
    ext T
    simp [Finset.card_eq_zero]
  · have hn : S.card = n := by omega
    have hSu : S = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]; exact hn
    subst hSu
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [Finset.card_univ, ← Finset.card_eq_iff_eq_univ]

lemma term_zero {n : ℕ} (F : Finset (Fin n) → ℝ) (S : Finset (Fin n))
    (hS : ¬ (1 ≤ S.card ∧ S.card < n)) (b : ℝ) :
    F S ^ 2 * Real.logb b ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
      F T ^ 2) / F S ^ 2) = 0 := by
  rw [filter_extremal S hS, Finset.sum_singleton]
  by_cases h : F S ^ 2 = 0
  · rw [h]; simp
  · rw [div_self h, Real.logb_one, mul_zero]

lemma bridge (F : ∀ {n : ℕ}, ((Fin n → Bool) → Bool) → Finset (Fin n) → ℝ)
    (I : ∀ {n : ℕ}, ((Fin n → Bool) → Bool) → ℝ)
    (hI : ∀ {n : ℕ} (f : (Fin n → Bool) → Bool), 0 ≤ I f) :
  (∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ f : (Fin n → Bool) → Bool,
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
      F f S ^ 2 *
        Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
          F f T ^ 2) / F f S ^ 2)
      ≤ (K : ℝ) * I f) →
  (∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    ∑ S : Finset (Fin n), F f S ^ 2 *
      Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
        F f T ^ 2) / F f S ^ 2)
      ≤ C * I f) := by
  rintro ⟨K, hK⟩
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K / Real.log 2, fun n f => ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter _) (fun S hS => term_zero (F f) S
    (Finset.mem_filter.mp hS).2 2), add_zero]
  have heq : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
      F f S ^ 2 * Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) =>
        T.card = S.card), F f T ^ 2) / F f S ^ 2) =
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
      F f S ^ 2 * Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) =>
        T.card = S.card), F f T ^ 2) / F f S ^ 2)) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Real.logb, mul_div_assoc]
  rw [heq, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl]
  by_cases hn : 2 ≤ n
  · exact hK n hn f
  · have hempty : Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n) = ∅ := by
      apply Finset.filter_false_of_mem
      intro S _ h
      omega
    rw [hempty, Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) (hI f)

end OMAAuxWpc

open OMA.S_wpc_entropy_influence_conjecture

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R1_H2_R1.H1 :=
  OMAAuxWpc.bridge (fun f S => fourier f S) (fun f => totalInfluence f)
    (fun f => by
      unfold totalInfluence
      exact Finset.sum_nonneg (fun S _ => by positivity))
