import OMAStatements.S_mo_258536

/-!
Put `θ k = π k / (2 n + 1)`. From `sin (2 θ) = 2 sin θ cos θ`,
`(∏ 2 cos θ k) * (∏ sin θ k) = ∏ sin (2 θ k)` over `1 ≤ k ≤ n`. The map
`k ↦ 2 k` (if `2 k ≤ n`) or `2 n + 1 - 2 k` (otherwise) is a permutation of `{1, …, n}` under which
`sin (2 θ k) = sin (θ (σ k))`, so the right-hand side is `∏ sin θ k`, which is positive. Hence
`∏ 2 cos θ k = 1` and `K 1 n = (∏ 2 cos θ k) ^ 2 = 1`.
-/

namespace MO258536

theorem prod_sin_double (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, Real.sin (2 * (Real.pi * (k : ℝ) / (2 * n + 1)))
      = ∏ k ∈ Finset.Icc 1 n, Real.sin (Real.pi * (k : ℝ) / (2 * n + 1)) := by
  refine Finset.prod_nbij' (fun k => if 2 * k ≤ n then 2 * k else 2 * n + 1 - 2 * k)
    (fun j => if j % 2 = 0 then j / 2 else (2 * n + 1 - j) / 2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    split_ifs <;> omega
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    split_ifs <;> omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    split_ifs <;> omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    split_ifs <;> omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    split_ifs with h
    · congr 1
      push_cast
      ring
    · have hcast : ((2 * n + 1 - 2 * k : ℕ) : ℝ) = 2 * (n : ℝ) + 1 - 2 * (k : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hcast, ← Real.sin_pi_sub]
      congr 1
      field_simp

theorem prod_two_cos (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, (2 * Real.cos (Real.pi * (k : ℝ) / (2 * n + 1))) = 1 := by
  have hpos : ∀ k ∈ Finset.Icc 1 n, 0 < Real.sin (Real.pi * (k : ℝ) / (2 * n + 1)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk.2
    have hden : (0 : ℝ) < 2 * n + 1 := by positivity
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hden]
    exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
  have hS : 0 < ∏ k ∈ Finset.Icc 1 n, Real.sin (Real.pi * (k : ℝ) / (2 * n + 1)) :=
    Finset.prod_pos hpos
  have h := prod_sin_double n
  have e : ∏ k ∈ Finset.Icc 1 n, Real.sin (2 * (Real.pi * (k : ℝ) / (2 * n + 1)))
      = (∏ k ∈ Finset.Icc 1 n, (2 * Real.cos (Real.pi * (k : ℝ) / (2 * n + 1))))
        * ∏ k ∈ Finset.Icc 1 n, Real.sin (Real.pi * (k : ℝ) / (2 * n + 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Real.sin_two_mul]
    ring
  rw [e] at h
  exact mul_right_cancel₀ hS.ne' (h.trans (one_mul _).symm)

end MO258536

theorem OMA.solution : type_of% @OMA.S_mo_258536.main := by
  intro n
  unfold OMA.S_mo_258536.K
  have h1 : ∏ l ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc 1 n),
        ∑ j : Fin 1, 4 * Real.cos (Real.pi * (l j : ℝ) / (2 * n + 1)) ^ 2
      = ∏ k ∈ Finset.Icc 1 n, (2 * Real.cos (Real.pi * (k : ℝ) / (2 * n + 1))) ^ 2 := by
    refine Finset.prod_nbij' (fun l => l 0) (fun k _ => k) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      exact Fintype.mem_piFinset.mp hl 0
    · intro k hk
      exact Fintype.mem_piFinset.mpr fun _ => hk
    · intro l _
      funext j
      show l 0 = l j
      rw [Subsingleton.elim j 0]
    · intro k _
      rfl
    · intro l _
      rw [Fin.sum_univ_one]
      ring
  rw [h1, Finset.prod_pow, MO258536.prod_two_cos, one_pow]
