import OMAStatements.S_mo_363058
import Mathlib

namespace OMA.W246A

open OMA.S_mo_363058

theorem hot_ne_dark {n : ℕ} (i : Fin n) : (hot i : Fin n → Bool) ≠ dark := by
  intro h
  have := congrFun h i
  simp [hot, dark] at this

theorem hot_inj {n : ℕ} {i k : Fin n} (h : (hot i : Fin n → Bool) = hot k) : i = k := by
  have := congrFun h i
  simpa [hot, eq_comm] using this

theorem term_eq {n : ℕ} (i : Fin n) (x y : Fin n → Bool) :
    (∏ j : Fin n, if j = i then B (x j) (y j) else A (x j) (y j)) =
      (if x = hot i ∧ y = dark then (1 : ℝ) else 0) +
        (if x = dark ∧ y = hot i then (1 : ℝ) else 0) := by
  by_cases h1 : x = hot i ∧ y = dark
  · obtain ⟨rfl, rfl⟩ := h1
    have hn : ¬ ((hot i : Fin n → Bool) = dark ∧ (dark : Fin n → Bool) = hot i) :=
      fun h => hot_ne_dark i h.1
    rw [if_pos ⟨rfl, rfl⟩, if_neg hn]
    simp only [add_zero]
    apply Finset.prod_eq_one
    intro j _
    by_cases hj : j = i
    · subst hj; simp [B, hot, dark]
    · simp [hj, A, hot, dark]
  by_cases h2 : x = dark ∧ y = hot i
  · obtain ⟨rfl, rfl⟩ := h2
    rw [if_neg h1, if_pos ⟨rfl, rfl⟩]
    simp only [zero_add]
    apply Finset.prod_eq_one
    intro j _
    by_cases hj : j = i
    · subst hj; simp [B, hot, dark]
    · simp [hj, A, hot, dark]
  rw [if_neg h1, if_neg h2, add_zero]
  by_contra hne
  have hall : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (if j = i then B (x j) (y j) else A (x j) (y j)) ≠ 0 := by
    intro j hj h0
    exact hne (Finset.prod_eq_zero hj h0)
  have hA : ∀ j, j ≠ i → x j = false ∧ y j = false := by
    intro j hj
    have := hall j (Finset.mem_univ j)
    rw [if_neg hj] at this
    by_contra hc
    exact this (by simp only [A]; rw [if_neg hc])
  have hB : x i ≠ y i := by
    have := hall i (Finset.mem_univ i)
    rw [if_pos rfl] at this
    by_contra hc
    exact this (by simp only [B]; rw [if_neg (not_not.mpr hc)])
  cases hx : x i <;> cases hy : y i
  · exact hB (by rw [hx, hy])
  · apply h2
    constructor
    · funext j
      by_cases hj : j = i
      · subst hj; simp [dark, hx]
      · simp [dark, (hA j hj).1]
    · funext j
      by_cases hj : j = i
      · subst hj; simp [hot, hy]
      · simp [hot, hj, (hA j hj).2]
  · apply h1
    constructor
    · funext j
      by_cases hj : j = i
      · subst hj; simp [hot, hx]
      · simp [hot, hj, (hA j hj).1]
    · funext j
      by_cases hj : j = i
      · subst hj; simp [dark, hy]
      · simp [dark, (hA j hj).2]
  · exact hB (by rw [hx, hy])

theorem inner_sum {n : ℕ} (r : ℝ) (i : Fin n) (x : Fin n → Bool) :
    (∑ y : Fin n → Bool, (∏ j : Fin n, if j = i then B (x j) (y j) else A (x j) (y j)) * v r y)
      = (if x = hot i then v (n := n) r dark else 0) + (if x = dark then v r (hot i) else 0) := by
  simp_rw [term_eq, add_mul, Finset.sum_add_distrib]
  congr 1
  · by_cases hx : x = hot i
    · simp [hx]
    · simp [hx]
  · by_cases hx : x = dark
    · simp [hx]
    · simp [hx]

theorem v_dark {n : ℕ} (r : ℝ) : v (n := n) r dark = r := by simp [v]

theorem v_hot {n : ℕ} (r : ℝ) (i : Fin n) : v (n := n) r (hot i) = 1 := by
  simp only [v]
  rw [if_neg (hot_ne_dark i), if_pos ⟨i, rfl⟩]

theorem L_apply (n : ℕ) (x y : Fin n → Bool) :
    L n x y = ∑ i : Fin n, ∏ j : Fin n, if j = i then B (x j) (y j) else A (x j) (y j) := rfl

theorem part1 : A * B ≠ B * A := by
  intro h
  have := congrFun (congrFun h false) true
  simp [Matrix.mul_apply, A, B] at this

end OMA.W246A

open OMA.S_mo_363058 OMA.W246A in
theorem OMA.solution : type_of% @OMA.S_mo_363058.main := by
  refine ⟨part1, ?_⟩
  intro n hn r hr
  constructor
  · intro h
    have := congrFun h (hot ⟨0, hn⟩)
    rw [v_hot] at this
    simp at this
  · funext x
    simp only [Matrix.mulVec, dotProduct, L_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [inner_sum, Finset.sum_add_distrib]
    by_cases hd : x = dark
    · subst hd
      have : ∀ i : Fin n, ¬ ((dark : Fin n → Bool) = hot i) := fun i h => hot_ne_dark i h.symm
      simp only [this, if_false, if_true, v_hot, v_dark, Finset.sum_const_zero, zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [← hr]; ring
    · simp only [hd, if_false, Finset.sum_const_zero, add_zero]
      by_cases hh : ∃ k, x = hot k
      · obtain ⟨k, rfl⟩ := hh
        have : ∀ i : Fin n, ((hot k : Fin n → Bool) = hot i ↔ i = k) :=
          fun i => ⟨fun h => (hot_inj h).symm, fun h => h ▸ rfl⟩
        simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true, v_dark, v_hot, mul_one]
      · push Not at hh
        have hv : v r x = 0 := by simp only [v]; rw [if_neg hd, if_neg (by push Not; exact hh)]
        rw [hv, mul_zero]
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg (hh i)]
