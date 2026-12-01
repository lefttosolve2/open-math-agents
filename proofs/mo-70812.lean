import OMAStatements.S_mo_70812

open OMA.S_mo_70812

theorem OMA.solution : type_of% @OMA.S_mo_70812.main := by
  intro f
  classical
  let g : ℕ × ℕ × ℕ → ENNReal := fun x =>
    if 2 * x.2.2 ≤ x.1 + x.2.1 then f x.1 x.2.1 x.2.2 (x.1 + x.2.1 - 2 * x.2.2) else 0
  let h : ℕ × ℕ × ℕ → ENNReal := fun y =>
    if y.2.2 ≤ 2 * y.2.1 + y.1 then f y.2.2 (2 * y.2.1 + y.1 - y.2.2) y.2.1 y.1 else 0
  have hL : (∑' n : ℕ, ∑' m : ℕ, ∑ μ ∈ Finset.range ((m + n) / 2 + 1),
      f n m μ (n + m - 2 * μ)) = ∑' x, g x := by
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun n => ?_
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun m => ?_
    rw [sum_eq_tsum_indicator]
    refine tsum_congr fun μ => ?_
    simp only [g, Set.indicator, Finset.coe_range, Set.mem_Iio]
    congr 1
    apply propext
    omega
  have hR : (∑' l : ℕ, ∑' μ : ℕ, ∑ n ∈ Finset.range (2 * μ + l + 1),
      f n (2 * μ + l - n) μ l) = ∑' y, h y := by
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun l => ?_
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun μ => ?_
    rw [sum_eq_tsum_indicator]
    refine tsum_congr fun n => ?_
    simp only [h, Set.indicator, Finset.coe_range, Set.mem_Iio]
    congr 1
    apply propext
    omega
  rw [hL, hR]
  refine tsum_eq_tsum_of_ne_zero_bij
    (fun y => (y.1.2.2, 2 * y.1.2.1 + y.1.1 - y.1.2.2, y.1.2.1)) ?_ ?_ ?_
  · rintro ⟨⟨l, μ, n⟩, hy⟩ ⟨⟨l', μ', n'⟩, hy'⟩ he
    simp only [Function.mem_support, h, ne_eq, ite_eq_right_iff, Classical.not_imp] at hy hy'
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3⟩ := he
    have : l = l' := by omega
    subst h1; subst h3; subst this
    rfl
  · rintro ⟨n, m, μ⟩ hx
    simp only [Function.mem_support, g, ne_eq, ite_eq_right_iff, Classical.not_imp] at hx
    refine ⟨⟨(n + m - 2 * μ, μ, n), ?_⟩, ?_⟩
    · simp only [Function.mem_support, h, ne_eq]
      rw [if_pos (by omega), show 2 * μ + (n + m - 2 * μ) - n = m by omega]
      exact hx.2
    · simp only [Prod.mk.injEq, true_and, and_true]
      omega
  · rintro ⟨⟨l, μ, n⟩, hy⟩
    simp only [Function.mem_support, h, ne_eq, ite_eq_right_iff, Classical.not_imp] at hy
    simp only [g, h]
    rw [if_pos (by omega), if_pos hy.1, show n + (2 * μ + l - n) - 2 * μ = l by omega]
