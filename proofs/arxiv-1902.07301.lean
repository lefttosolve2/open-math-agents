import OMAStatements.S_arxiv_1902_07301

open scoped BigOperators Function
open OMA.S_arxiv_1902_07301

private lemma leave_row {P : Type} [PartialOrder P] (p : P) (I : LowerSet P) :
    leave p (row I) = enter p I := by
  classical
  have ha : IsAntichain (· ≤ ·) {x | Minimal (· ∉ I) x} := by
    intro x hx y hy hxy hle
    change Minimal (· ∉ I) x at hx
    change Minimal (· ∉ I) y at hy
    exact hxy (hy.eq_of_ge hx.prop hle).symm
  unfold leave enter row
  rw [ha.maximal_mem_lowerClosure_iff_mem]
  by_cases hp : Minimal (· ∉ I) p <;> simp [hp]

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_07301.main := by
  classical
  intro P _ _ δ hCDE I k _ hperiod
  let s (i : ℕ) := (row^[i]) I
  let w (J : LowerSet P) : ℝ := ∑ i ∈ Finset.range k, if s i = J then 1 else 0
  have hcount (f : LowerSet P → ℝ) :
      (∑ J, w J * f J) = ∑ i ∈ Finset.range k, f (s i) := by
    simp only [w, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  have hshift (f : LowerSet P → ℝ) :
      (∑ i ∈ Finset.range k, f (s (i + 1))) = ∑ i ∈ Finset.range k, f (s i) := by
    have hends : f (s k) = f (s 0) := by simp [s, hperiod]
    have hs₁ := Finset.sum_range_succ (fun i => f (s i)) k
    have hs₂ := Finset.sum_range_succ' (fun i => f (s i)) k
    linarith
  have hbal (p : P) :
      (∑ J, w J * enter p J) = ∑ J, w J * leave p J := by
    rw [hcount, hcount, ← hshift (leave p)]
    apply Finset.sum_congr rfl
    intro i _
    rw [show s (i + 1) = row (s i) from Function.iterate_succ_apply' row i I, leave_row]
  have hpos (J : LowerSet P) : 0 ≤ w J :=
    Finset.sum_nonneg (fun i _ => by split <;> norm_num)
  have hmass : (∑ J, w J) = (k : ℝ) := by
    simpa using hcount (fun _ => (1 : ℝ))
  have h := hCDE w hpos hbal
  rw [hcount, hmass] at h
  simpa [mul_comm] using h
