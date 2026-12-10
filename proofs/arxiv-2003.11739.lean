import OMAStatements.S_arxiv_2003_11739

open OMA.S_arxiv_2003_11739

namespace OMA.P_arxiv_2003_11739

theorem key {m : ℕ} (i0 : Fin m) (a : Fin m → ℝ) (c : ℝ) (hc : 0 < c) :
    {s : Fin m → ℝ | ∀ J : Finset (Fin m), -c ≤ ∑ i ∈ J, (s i - a i)} =
      convexHull ℝ {s : Fin m → ℝ | ∃ u : Fin m,
        a u - c ≤ s u ∧ ∀ i, i ≠ u → a i ≤ s i} := by
  apply Set.Subset.antisymm
  · intro s hs
    simp only [Set.mem_setOf_eq] at hs
    set y : Fin m → ℝ := fun i => min (s i - a i) 0 with hy
    have hsum : -c ≤ ∑ i, y i := by
      have h := hs (Finset.univ.filter (fun i => s i - a i < 0))
      rw [Finset.sum_filter] at h
      refine h.trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro i _
      simp only [hy]
      split_ifs with h1
      · rw [min_eq_left h1.le]
      · rw [min_eq_right (not_lt.mp h1)]
    set x : Fin m → ℝ := fun i => y i - if i = i0 then (c + ∑ j, y j) else 0 with hx
    have hxy : ∀ i, x i ≤ y i := by
      intro i
      simp only [hx]
      split_ifs <;> linarith
    have hx0 : ∀ i, x i ≤ 0 := fun i => (hxy i).trans (min_le_right _ _)
    have hxs : ∀ i, x i ≤ s i - a i := fun i => (hxy i).trans (min_le_left _ _)
    have hxsum : ∑ i, x i = -c := by
      simp only [hx, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    set w : Fin m → ℝ := fun u => -x u / c with hw
    set q : Fin m → Fin m → ℝ := fun u i => s i - x i - if i = u then c else 0 with hq
    have hw0 : ∀ u ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w u :=
      fun u _ => div_nonneg (by linarith [hx0 u]) hc.le
    have hw1 : ∑ u, w u = 1 := by
      simp only [hw, ← Finset.sum_div, Finset.sum_neg_distrib, hxsum, neg_neg]
      exact div_self hc.ne'
    have hqmem : ∀ u ∈ (Finset.univ : Finset (Fin m)), q u ∈ {s : Fin m → ℝ | ∃ u : Fin m,
        a u - c ≤ s u ∧ ∀ i, i ≠ u → a i ≤ s i} := by
      intro u _
      refine ⟨u, ?_, ?_⟩
      · simp only [hq, if_true]
        linarith [hxs u]
      · intro i hi
        simp only [hq, if_neg hi]
        linarith [hxs i]
    have hcomb : ∑ u, w u • q u = s := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hq, mul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      simp only [hw]
      field_simp
      ring
    rw [← hcomb]
    exact (convex_convexHull ℝ _).sum_mem hw0 hw1
      (fun u hu => subset_convexHull ℝ _ (hqmem u hu))
  · apply convexHull_min
    · rintro s ⟨u, hu, hi⟩ J
      by_cases huJ : u ∈ J
      · rw [← Finset.add_sum_erase J _ huJ]
        have : 0 ≤ ∑ i ∈ J.erase u, (s i - a i) :=
          Finset.sum_nonneg (fun i hiJ => by linarith [hi i (Finset.ne_of_mem_erase hiJ)])
        linarith
      · have : 0 ≤ ∑ i ∈ J, (s i - a i) := Finset.sum_nonneg (fun i hiJ => by
          have hne : i ≠ u := fun h => huJ (h ▸ hiJ)
          linarith [hi i hne])
        linarith
    · intro s hs t ht α β hα hβ hαβ
      simp only [Set.mem_setOf_eq] at hs ht ⊢
      intro J
      have e : ∑ i ∈ J, ((α • s + β • t) i - a i)
          = α * ∑ i ∈ J, (s i - a i) + β * ∑ i ∈ J, (t i - a i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (a i) * hαβ
      rw [e]
      have h1 := mul_le_mul_of_nonneg_left (hs J) hα
      have h2 := mul_le_mul_of_nonneg_left (ht J) hβ
      have h3 : c * (α + β) = c := by rw [hαβ, mul_one]
      nlinarith

end OMA.P_arxiv_2003_11739

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_11739.main := by
  intro n m hn hm r hr1 hr2 p hp a c
  have hc : 0 < c := by
    show 0 < (n : ℝ) * (1 - r⁻¹)
    apply mul_pos (by exact_mod_cast hn)
    have : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
    linarith
  exact OMA.P_arxiv_2003_11739.key ⟨0, by omega⟩ a c hc
