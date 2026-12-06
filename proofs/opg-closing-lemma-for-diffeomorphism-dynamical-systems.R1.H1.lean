import OMAReductions.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1
import Mathlib

/-! If `p` is already periodic take `g = f`. In dimension `0` the chart source at `p` is `{p}`
(an injective map into a point), so `{p}` is open and nonwandering makes `p` periodic. Otherwise
apply the hypothesis with order `max o 1` and `k ≥ 1/ε`. -/

open OMA.S_opg_closing_lemma_for_diffeomorphism_dynamical_systems

theorem OMA.solution :
    OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1.H1 := by
  intro h d M _ _ _ _ _ _ r hr f p hp o m ho s t K hK ε hε
  by_cases hper : ∃ n : ℕ, 0 < n ∧ ((f : M → M)^[n]) p = p
  · exact ⟨f, hper, fun i => ⟨(hK i).2, fun l _ z _ => by rw [sub_self, norm_zero]; exact hε⟩⟩
  push_neg at hper
  rcases Nat.eq_zero_or_pos d with hd | hd
  · exfalso
    subst hd
    have hsrc : (chartAt (EuclideanSpace ℝ (Fin 0)) p).source = {p} := by
      ext q
      constructor
      · intro hq
        exact (chartAt (EuclideanSpace ℝ (Fin 0)) p).injOn hq (mem_chart_source _ p)
          (by ext i; exact Fin.elim0 i)
      · rintro rfl
        exact mem_chart_source _ q
    have hU : ({p} : Set M) ∈ nhds p := by
      rw [← hsrc]
      exact (chartAt (EuclideanSpace ℝ (Fin 0)) p).open_source.mem_nhds (mem_chart_source _ p)
    obtain ⟨n, hn, q, hq1, hq2⟩ := hp {p} hU
    rw [Set.mem_singleton_iff] at hq1
    subst hq1
    exact hper n hn hq2
  · have hk : 1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ) < ε := by
      have h1 : 1 / ε < (⌈1 / ε⌉₊ : ℕ) + 1 := lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
      rw [div_lt_iff₀ hε] at h1
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have ho' : ((max o 1 : ℕ) : ℕ∞) ≤ r := by
      rcases le_total o 1 with h1 | h1
      · rw [max_eq_right h1]; exact_mod_cast hr
      · rw [max_eq_left h1]; exact ho
    obtain ⟨g, hg, hgi⟩ := h d M hd r hr f p hp hper (max o 1) m (le_max_right _ _) ho' s t K hK
      ⌈1 / ε⌉₊
    exact ⟨g, hg, fun i => ⟨(hgi i).1, fun l hl z hz =>
      lt_trans ((hgi i).2 l (le_trans hl (le_max_left _ _)) z hz) hk⟩⟩
