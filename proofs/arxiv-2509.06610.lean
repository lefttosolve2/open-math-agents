import OMAStatements.S_arxiv_2509_06610
import Mathlib

/-!
Since `(1 / e - 1)² e = (1 / e - 1) + (e - 1)` and the `e i` sum to `3`, the two sums are equal:
`∑ (1 / e i - 1)² e i = ∑ (1 / e i - 1)`. This common value is positive because every term of
the first sum is nonnegative and the term with `e i ≠ 1` is positive. Dividing by it, the
equation says `p / (2 μ) = 1 / τ`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06610.main := by
  intro ev p μ τ hpos hsum hne hp hμ hτ
  have hb : ∑ i, (1 / ev i - 1) ^ 2 * ev i = ∑ i, (1 / ev i - 1) := by
    have h : ∀ i, (1 / ev i - 1) ^ 2 * ev i = (1 / ev i - 1) + (ev i - 1) := by
      intro i
      have h0 := (hpos i).ne'
      linear_combination ((ev i)⁻¹ - 2) * (mul_inv_cancel₀ h0)
    have h2 : ∑ i, (ev i - 1) = 0 := by
      rw [Finset.sum_sub_distrib, hsum]
      simp
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, h2, add_zero]
  have ha : 0 < ∑ i, (1 / ev i - 1) := by
    rw [← hb]
    obtain ⟨i, hi⟩ := hne
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ (1 / ev j - 1) ^ 2 * ev j :=
      fun j _ => mul_nonneg (sq_nonneg _) (hpos j).le
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn (Finset.mem_univ i))
    have h3 : 1 / ev i - 1 ≠ 0 := by
      intro h0
      apply hi
      have h1 : 1 / ev i = 1 := by linarith
      rw [div_eq_iff (hpos i).ne'] at h1
      linarith
    exact lt_of_le_of_ne (hnn i (Finset.mem_univ i))
      (Ne.symm (mul_ne_zero (pow_ne_zero 2 h3) (hpos i).ne'))
  rw [hb]
  obtain ⟨a, ha_def⟩ : ∃ a, a = ∑ i, (1 / ev i - 1) := ⟨_, rfl⟩
  rw [← ha_def] at ha ⊢
  constructor
  · intro h
    have h3 : a * (p / (2 * μ) - 1 / τ) = 0 := by linear_combination -h
    have h2 : p / (2 * μ) = 1 / τ := by
      rcases mul_eq_zero.mp h3 with h0 | h0
      · exact absurd h0 ha.ne'
      · linarith
    rw [div_eq_div_iff (by positivity) hτ.ne'] at h2
    rw [eq_div_iff hp.ne']
    linarith
  · intro h
    rw [h, one_div_div]
