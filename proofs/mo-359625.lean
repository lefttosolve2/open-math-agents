import OMAStatements.S_mo_359625
import Mathlib

namespace OMA.P_mo_359625

open Polynomial OMA.S_mo_359625

private lemma eval_distancePoly (g : Curve) (q : Point) (t : ℝ) :
    (distancePoly g q).eval t = distanceSq g q t := by
  simp only [distancePoly, distanceSq, position, Polynomial.eval_finsetSum, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat]

private lemma candidates_subset_Icc (g : Curve) (q : Point) {t : ℝ}
    (ht : t ∈ candidates g q) : t ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [candidates, Finset.mem_insert, Finset.mem_filter, Multiset.mem_toFinset] at ht
  rcases ht with rfl | rfl | ⟨_, h0, h1⟩
  · exact ⟨le_refl 0, zero_le_one⟩
  · exact ⟨zero_le_one, le_refl 1⟩
  · exact ⟨le_of_lt h0, le_of_lt h1⟩

private lemma exists_min_candidate (g : Curve) (q : Point) :
    ∃ t ∈ candidates g q, ∀ v ∈ Set.Icc (0 : ℝ) 1, distanceSq g q t ≤ distanceSq g q v := by
  have hcont : Continuous (distanceSq g q) := by
    have heq : distanceSq g q = fun t => (distancePoly g q).eval t :=
      funext (fun t => (eval_distancePoly g q t).symm)
    rw [heq]
    exact (distancePoly g q).continuous
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hcont.continuousOn
  by_cases hder : (distancePoly g q).derivative = 0
  · refine ⟨0, by simp [candidates], fun v hv => ?_⟩
    have hconst := Polynomial.eq_C_of_derivative_eq_zero hder
    have h0 : distanceSq g q 0 = distanceSq g q v := by
      rw [← eval_distancePoly, ← eval_distancePoly, hconst]
      simp
    exact le_of_eq h0
  · by_cases h0 : t₀ = 0
    · exact ⟨0, by simp [candidates], fun v hv => h0 ▸ ht₀_min hv⟩
    · by_cases h1 : t₀ = 1
      · exact ⟨1, by simp [candidates], fun v hv => h1 ▸ ht₀_min hv⟩
      · have ht0 : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (Ne.symm h0)
        have ht1 : t₀ < 1 := lt_of_le_of_ne ht₀_mem.2 h1
        have hloc : IsLocalMin (distanceSq g q) t₀ :=
          ht₀_min.isLocalMin (Icc_mem_nhds ht0 ht1)
        have hderiv : HasDerivAt (distanceSq g q) ((distancePoly g q).derivative.eval t₀) t₀ := by
          have heq : distanceSq g q = fun t => (distancePoly g q).eval t :=
            funext (fun t => (eval_distancePoly g q t).symm)
          rw [heq]
          exact (distancePoly g q).hasDerivAt t₀
        have heval0 : (distancePoly g q).derivative.eval t₀ = 0 :=
          hloc.hasDerivAt_eq_zero hderiv
        have hroot : t₀ ∈ (distancePoly g q).derivative.roots :=
          (Polynomial.mem_roots hder).mpr heval0
        refine ⟨t₀, ?_, fun v hv => ht₀_min hv⟩
        simp only [candidates, Finset.mem_insert, Finset.mem_filter, Multiset.mem_toFinset]
        exact Or.inr (Or.inr ⟨hroot, ht0, ht1⟩)

private lemma boxDistanceSq_le_distanceSq (g : Curve) (q : Point) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : boxDistanceSq g q ≤ distanceSq g q t := by
  apply Finset.sum_le_sum
  intro k _
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hw0 : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
  have hw1 : 0 ≤ 2 * (1 - t) * t := by nlinarith
  have hw2 : 0 ≤ t ^ 2 := sq_nonneg _
  have hwsum : (1 - t) ^ 2 + 2 * (1 - t) * t + t ^ 2 = 1 := by ring
  set m := min (g.a k) (min (g.b k) (g.c k))
  set M := max (g.a k) (max (g.b k) (g.c k))
  have hm_a : m ≤ g.a k := min_le_left _ _
  have hm_b : m ≤ g.b k := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm_c : m ≤ g.c k := le_trans (min_le_right _ _) (min_le_right _ _)
  have hM_a : g.a k ≤ M := le_max_left _ _
  have hM_b : g.b k ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM_c : g.c k ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hpos_lo : m ≤ position g t k := by
    unfold position
    nlinarith
  have hpos_hi : position g t k ≤ M := by
    unfold position
    nlinarith
  set d := max 0 (max (m - q k) (q k - M))
  have hd_nonneg : 0 ≤ d := le_max_left _ _
  have hd_cases : d = 0 ∨ d = m - q k ∨ d = q k - M := by
    rcases max_choice (0 : ℝ) (max (m - q k) (q k - M)) with h | h
    · exact Or.inl h
    · rcases max_choice (m - q k) (q k - M) with h' | h'
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  rcases hd_cases with h | h | h
  · rw [h]; nlinarith
  · rw [h] at hd_nonneg ⊢; nlinarith
  · rw [h] at hd_nonneg ⊢; nlinarith

end OMA.P_mo_359625

open OMA.S_mo_359625 OMA.P_mo_359625 in
theorem OMA.solution : type_of% @OMA.S_mo_359625.main := by
  intro n hn g q
  constructor
  · have hmin : ∀ i : Fin n,
        ∃ t ∈ candidates (g i) q, ∀ v ∈ Set.Icc (0 : ℝ) 1,
          distanceSq (g i) q t ≤ distanceSq (g i) q v :=
      fun i => exists_min_candidate (g i) q
    choose tc htc_mem htc_min using hmin
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_min⟩ :=
      Finset.exists_min_image Finset.univ (fun i => distanceSq (g i) q (tc i)) hne
    refine ⟨i₀, tc i₀, htc_mem i₀, fun j v hv => ?_⟩
    exact le_trans (hi₀_min j (Finset.mem_univ j)) (htc_min j v hv)
  · intro i t _ht
    constructor
    · intro h j _ v hv
      exact h j v (candidates_subset_Icc (g j) q hv)
    · intro h j v hv
      by_cases hbox : boxDistanceSq (g j) q < distanceSq (g i) q t
      · obtain ⟨tj, htj_mem, htj_min⟩ := exists_min_candidate (g j) q
        exact le_trans (h j hbox tj htj_mem) (htj_min v hv)
      · exact le_trans (not_lt.mp hbox) (boxDistanceSq_le_distanceSq (g j) q hv)
