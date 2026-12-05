import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1

/-!
Bridge: the natural-number form "for every k ≥ 1, eventually (k - 1) N ≤ k Nd" implies the
little-o form "(1 - o(T)) N ≤ Nd". We take `o T = max 0 ((N - Nd) / N)`, which gives the
inequality exactly for every `T`, and the hypothesis bounds `o T ≤ 1 / k` eventually for every
`k`, so `o → 0`.
-/

namespace OMABridgeDirichletSimple

open ZetaZeros Filter

lemma ratio_le {n d k : ℕ} (hk : 1 ≤ k) (h : (k - 1) * n ≤ k * d) :
    ((n : ℝ) - d) / n ≤ 1 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : ((k : ℝ) - 1) * n ≤ k * d := by
    have := (Nat.cast_le (α := ℝ)).mpr h
    push_cast [Nat.cast_sub hk] at this
    exact this
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_div_iff₀ hn' hk']
    nlinarith

lemma main_ineq (n d : ℕ) :
    (1 - max 0 (((n : ℝ) - d) / n)) * n ≤ d := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rcases le_total (((n : ℝ) - d) / n) 0 with h | h
    · rw [max_eq_left h]
      rw [div_nonpos_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · linarith
      · linarith
    · rw [max_eq_right h]
      field_simp
      linarith

end OMABridgeDirichletSimple

open ZetaZeros Filter in
theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H2_R1.H1 := by
  intro h2 M _ χ hχ
  refine ⟨fun T => max 0 (((N (DirichletCharacter.LFunction χ) T (2 * T) : ℝ) - Nd (DirichletCharacter.LFunction χ) T (2 * T)) / N (DirichletCharacter.LFunction χ) T (2 * T)), ?_, ?_⟩
  · rw [show (1 : ℝ → ℝ) = fun _ => (1 : ℝ) from rfl, Asymptotics.isLittleO_one_iff]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨T₀, hT₀⟩ := h2 M χ hχ (k + 1) (by omega)
    refine ⟨T₀, fun T hT => ?_⟩
    have hb := OMABridgeDirichletSimple.ratio_le (by omega : 1 ≤ k + 1) (hT₀ T hT)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left _ _)]
    push_cast at hb
    exact max_lt hε (lt_of_le_of_lt hb hk)
  · intro T _
    exact OMABridgeDirichletSimple.main_ineq _ _
