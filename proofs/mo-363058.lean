import OMAStatements.S_mo_363058

open OMA.S_mo_363058
open scoped Matrix

private lemma hot_ne {n : ℕ} (i : Fin n) : hot i ≠ dark := by
  intro h
  have hh := congrFun h i
  simp [hot, dark] at hh

private lemma hot_inj {n : ℕ} : Function.Injective (hot (n := n)) := by
  intro i j h
  have hh := congrFun h i
  simpa [hot] using hh

private lemma word {n : ℕ} (i : Fin n) (x y : Fin n → Bool) :
    (∏ j : Fin n, if j = i then B (x j) (y j) else A (x j) (y j)) =
      (if x = dark ∧ y = hot i then 1 else 0) +
      (if x = hot i ∧ y = dark then 1 else 0) := by
  classical
  let good (j : Fin n) : Prop :=
    if j = i then x j ≠ y j else x j = false ∧ y j = false
  have hprod :
      (∏ j : Fin n, if j = i then B (x j) (y j) else A (x j) (y j)) =
        if ∀ j, good j then (1 : ℝ) else 0 := by
    calc
      _ = ∏ j, if good j then (1 : ℝ) else 0 := by
        apply Finset.prod_congr rfl
        intro j _
        by_cases h : j = i <;> simp [h, good, A, B]
      _ = _ := by
        by_cases hall : ∀ j, good j
        · simp [hall]
        · rw [if_neg hall]
          obtain ⟨j, hj⟩ := not_forall.mp hall
          exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  have hforms : (∀ j, good j) ↔
      (x = dark ∧ y = hot i) ∨ (x = hot i ∧ y = dark) := by
    constructor
    · intro h
      have hi : x i ≠ y i := by simpa [good] using h i
      have hrest (j : Fin n) (hj : j ≠ i) : x j = false ∧ y j = false := by
        simpa [good, hj] using h j
      cases hx : x i <;> cases hy : y i
      · exact (hi (hx.trans hy.symm)).elim
      · left
        constructor <;> funext j <;> by_cases hj : j = i
        · simpa [hj, dark] using hx
        · exact (hrest j hj).1
        · simpa [hj, hot] using hy
        · simpa [hot, hj] using (hrest j hj).2
      · right
        constructor <;> funext j <;> by_cases hj : j = i
        · simpa [hj, hot] using hx
        · simpa [hot, hj] using (hrest j hj).1
        · simpa [hj, dark] using hy
        · exact (hrest j hj).2
      · exact (hi (hx.trans hy.symm)).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) j <;>
        by_cases hj : j = i <;> simp [good, hj, hot, dark]
  rw [hprod]
  simp only [hforms]
  by_cases h₁ : x = dark ∧ y = hot i
  · obtain ⟨rfl, rfl⟩ := h₁
    simp [hot_ne i]
  · simp [h₁]

theorem OMA.solution : type_of% @OMA.S_mo_363058.main := by
  classical
  constructor
  · intro h
    have e := congrFun (congrFun h false) true
    simp [A, B, Matrix.mul_apply] at e
  · intro n hn r hr
    have hr0 : r ≠ 0 := by
      intro h
      subst r
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      norm_num at hr
      linarith
    refine ⟨?_, ?_⟩
    · intro h
      have e := congrFun h dark
      exact hr0 (by simpa [v] using e)
    · funext x
      change (∑ y, (∑ i : Fin n, ∏ j : Fin n,
        if j = i then B (x j) (y j) else A (x j) (y j)) * v r y) = r * v r x
      simp_rw [word, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [add_mul, Finset.sum_add_distrib, ite_and, ite_mul, one_mul, zero_mul]
      by_cases hx : x = dark
      · subst x
        simp [v, hot_ne, Ne.symm (hot_ne _), ← pow_two, hr]
      · by_cases hy : ∃ i, x = hot i
        · obtain ⟨i, rfl⟩ := hy
          simp [v, hot_ne, hot_inj.eq_iff, Finset.sum_ite_eq']
        · have hi (i : Fin n) : x ≠ hot i := fun h => hy ⟨i, h⟩
          simp [hx, hi, v]
