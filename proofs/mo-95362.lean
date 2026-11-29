import OMAStatements.S_mo_95362

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_95362.main := by
  intro H
  let p : ℕ → ℕ → ℝ × ℝ := fun i k =>
    if i = 0 then ((k : ℝ), 0) else ((3 + k : ℝ), if k = 2 then 1 else if k = 3 then 3 else 0)
  obtain ⟨q, hq⟩ := H 2 (by norm_num) p (by
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [p])
  set Q : ℝ → ℝ × ℝ := fun t => ∑ k ∈ Finset.range (3 * 2 + 1),
          (((3 * 2).choose k : ℝ) * t ^ k * (1 - t) ^ (3 * 2 - k)) • q k with hQ
  -- the first cubic is t ↦ (3t, 0)
  have hc1 : ∀ t : ℝ, (∑ k ∈ Finset.range 4,
      ((Nat.choose 3 k : ℝ) * t ^ k * (1 - t) ^ (3 - k)) • p 0 k) = (3 * t, 0) := by
    intro t
    simp only [p, if_true, Finset.sum_range_succ, Finset.sum_range_zero, Prod.smul_mk,
      smul_eq_mul, Prod.mk_add_mk]
    ext <;> simp <;> norm_num <;> ring
  have hc2 : (∑ k ∈ Finset.range 4,
      ((Nat.choose 3 k : ℝ) * (1 : ℝ) ^ k * (1 - 1) ^ (3 - k)) • p 1 k) = (6, 3) := by
    simp only [p, Finset.sum_range_succ, Finset.sum_range_zero, Prod.smul_mk,
      smul_eq_mul, Prod.mk_add_mk]
    ext <;> simp <;> norm_num
  have mem : ∀ z ∈ ⋃ i ∈ Finset.range 2, (fun t : ℝ => ∑ k ∈ Finset.range 4,
          ((Nat.choose 3 k : ℝ) * t ^ k * (1 - t) ^ (3 - k)) • p i k) '' Set.Icc 0 1,
      ∃ t ∈ Set.Icc (0 : ℝ) 1, Q t = z := by
    intro z hz
    rw [← hq] at hz
    exact hz
  -- the polynomial giving the second coordinate
  let Y : ℝ[X] := ∑ k ∈ Finset.range (3 * 2 + 1),
    C (((3 * 2).choose k : ℝ) * (q k).2) * X ^ k * (1 - X) ^ (3 * 2 - k)
  have hY : ∀ t, Y.eval t = (Q t).2 := by
    intro t
    simp only [Y, hQ, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one,
      Prod.fst_sum, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hinf : Set.Infinite {t : ℝ | Y.IsRoot t} := by
    apply Set.Infinite.of_image (fun t => (Q t).1)
    apply Set.Infinite.mono _ (Set.Icc_infinite (show (0 : ℝ) < 3 by norm_num))
    intro s hs
    obtain ⟨t, ht, hts⟩ := mem (s, 0) (by
      rw [Set.mem_iUnion₂]
      refine ⟨0, by simp, s / 3, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
      simp only
      rw [hc1]; congr 1; ring)
    refine ⟨t, ?_, by simp [hts]⟩
    show Y.IsRoot t
    rw [IsRoot, hY, hts]
  have hY0 : Y = 0 := Polynomial.eq_zero_of_infinite_isRoot Y hinf
  obtain ⟨t, _, ht⟩ := mem (6, 3) (by
    rw [Set.mem_iUnion₂]
    refine ⟨1, by simp, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact hc2)
  have := hY t
  rw [hY0, ht] at this
  simp at this

