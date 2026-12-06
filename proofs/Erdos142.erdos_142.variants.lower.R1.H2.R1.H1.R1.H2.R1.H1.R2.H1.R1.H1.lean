import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1

-- Credit: @agentcarlosian

/-! A large cyclic box sum forces a pointwise peak and many large derivative box sums. -/

open Finset BigOperators

private lemma cube_le_peak {P : ℕ} [NeZero P] (s : ℕ) (f : ZMod P → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (x : ZMod P) (h : Fin s → ZMod P) :
    (∏ ω : Finset (Fin s), f (x + ∑ j ∈ ω, h j)) ≤ |f x| := by
  let g (ω : Finset (Fin s)) := f (x + ∑ j ∈ ω, h j)
  change (∏ ω, g ω) ≤ |f x|
  apply (le_abs_self _).trans
  rw [← Finset.mul_prod_erase univ g (mem_univ (∅ : Finset (Fin s))), abs_mul, Finset.abs_prod]
  have he : g ∅ = f x := by simp [g]
  rw [he]
  exact mul_le_of_le_one_right (abs_nonneg _) (Finset.prod_le_one (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ hf _))

private lemma cube_count {P : ℕ} [NeZero P] (s : ℕ) (c : ℝ) :
    (∑ _x : ZMod P, ∑ _h : Fin s → ZMod P, c) = (P : ℝ) ^ (s + 1) * c := by
  simp [ZMod.card, pow_succ, mul_left_comm, mul_comm]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2_H1_R1.H1 := by
  classical
  intro k hk P _ hkP δ hδ _ f hf hbox
  let η := δ ^ (2 ^ (k - 1))
  have hdim : k - 1 + 1 = k := by omega
  have hs : k - 2 + 1 = k - 1 := by omega
  constructor
  · by_contra! hsmall
    have hlt : (∑ x : ZMod P, ∑ h : Fin (k - 1) → ZMod P,
        ∏ ω : Finset (Fin (k - 1)), f (x + ∑ j ∈ ω, h j)) <
        ∑ _x : ZMod P, ∑ _h : Fin (k - 1) → ZMod P, η := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro x _
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro h _
      exact (cube_le_peak _ f hf x h).trans_lt (hsmall x)
    rw [cube_count, hdim] at hlt
    exact (not_lt_of_ge hbox) hlt
  · let B (t : ZMod P) := ∑ x : ZMod P, ∑ h : Fin (k - 2) → ZMod P,
        ∏ ω : Finset (Fin (k - 2)), (f (x + ∑ j ∈ ω, h j) * f (x + ∑ j ∈ ω, h j + t))
    let V := (P : ℝ) ^ (k - 1)
    let T := univ.filter fun t ↦ V * η / 2 ≤ B t
    refine ⟨T, ?_, fun t ht ↦ (mem_filter.mp ht).2⟩
    have hP : 0 < (P : ℝ) := by exact_mod_cast (Fact.out : P.Prime).pos
    have hV : 0 < V := pow_pos hP _
    have hη : 0 ≤ η := by dsimp [η]; positivity
    have htotal : (P : ℝ) * V * η ≤ ∑ t, B t := by
      have he := OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R2.box_succ_eq (k - 2) f
      rw [hs] at he
      rw [← he]
      simpa only [V, η, ← pow_succ', hdim] using hbox
    have hbound (t : ZMod P) : B t ≤ V := by
      calc B t ≤ ∑ _x : ZMod P, ∑ _h : Fin (k - 2) → ZMod P, (1 : ℝ) := by
              apply sum_le_sum; intro x _; apply sum_le_sum; intro h _
              let g (y : ZMod P) := f y * f (y + t)
              have hg (y : ZMod P) : |g y| ≤ 1 := by
                change |f y * f (y + t)| ≤ 1
                rw [abs_mul]
                exact mul_le_one₀ (hf y) (abs_nonneg _) (hf _)
              exact (cube_le_peak _ g hg x h).trans (hg x)
           _ = V := by rw [cube_count, hs, mul_one]
    have hsum : (∑ t, B t) ≤ (T.card : ℝ) * V + (P : ℝ) * (V * η / 2) := by
      calc _ ≤ ∑ t : ZMod P, ((if t ∈ T then V else 0) + V * η / 2) := by
                apply sum_le_sum
                intro t _
                by_cases ht : t ∈ T
                · rw [if_pos ht]
                  exact (hbound t).trans (le_add_of_nonneg_right (by positivity))
                · have hbad : ¬ V * η / 2 ≤ B t := fun h ↦ ht (mem_filter.mpr ⟨mem_univ _, h⟩)
                  simpa [ht] using (lt_of_not_ge hbad).le
           _ = _ := by simp [Finset.sum_add_distrib, ZMod.card]
    change (P : ℝ) * η / 2 ≤ (T.card : ℝ)
    apply le_of_mul_le_mul_right (a := V) _ hV
    linarith only [htotal.trans hsum]
