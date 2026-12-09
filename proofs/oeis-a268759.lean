import OMAStatements.S_oeis_a268759

open scoped BigOperators

namespace OMA.S_oeis_a268759

private theorem beyond_outer (n p : ℕ) (i j : Fin (n + 1)) (h : i.val + p < j.val) :
    (Jone n ^ p) i j = 0 := by
  induction p generalizing i j with
  | zero =>
      have hij : i ≠ j := by
        intro he
        subst j
        omega
      simp [hij]
  | succ p ih =>
      rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : t.val ≤ i.val + 1
      · rw [ih t j (by omega), mul_zero]
      · have h₁ : t.val ≠ i.val + 1 := by omega
        have h₂ : i.val ≠ t.val + 1 := by omega
        simp [Jone, h₁, h₂]

private theorem outer_product (n p : ℕ) (i j : Fin (n + 1)) (h : j.val = i.val + p) :
    (Jone n ^ p) i j = ∏ t ∈ Finset.range p, upwardWeight n (i.val + t) := by
  induction p generalizing i j with
  | zero =>
      have hij : i = j := Fin.ext (by omega)
      subst j
      simp
  | succ p ih =>
      let next : Fin (n + 1) := ⟨i.val + 1, by have := j.isLt; omega⟩
      have hn : next.val = i.val + 1 := rfl
      rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single next]
      · have hw : Jone n i next = upwardWeight n i.val := by simp [Jone, hn]
        rw [hw, ih next j (by omega), Finset.prod_range_succ', mul_comm]
        congr 1
        · apply Finset.prod_congr rfl
          intro t _
          rw [hn]
          congr 1
          omega
      · intro t _ ht
        have hne : t.val ≠ i.val + 1 := by
          intro he
          exact ht (Fin.ext (he.trans hn.symm))
        by_cases ht' : t.val ≤ i.val + 1
        · rw [beyond_outer n p t j (by omega), mul_zero]
        · have hdown : i.val ≠ t.val + 1 := by omega
          simp [Jone, hne, hdown]
      · intro hnext
        exact (hnext (Finset.mem_univ _)).elim

private theorem factor_product (n k p : ℕ) :
    (∏ t ∈ Finset.range p, (k + t + 1) * (n - (k + t))) =
      (p.factorial * (k + p).choose p) * (p.factorial * (n - k).choose p) := by
  rw [Finset.prod_mul_distrib, ← Nat.ascFactorial_eq_factorial_mul_choose,
    ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  congr 1
  · apply Finset.prod_congr rfl
    intro t _
    omega
  · apply Finset.prod_congr rfl
    intro t _
    omega

private theorem weight_product (n k p : ℕ) (h : k + p ≤ n) :
    (∏ t ∈ Finset.range p, upwardWeight n (k + t)) =
      (p.factorial : ℝ) / 2 ^ p *
        Real.sqrt (((k + p).choose p : ℝ) * ((n - k).choose p : ℝ)) := by
  let rad (t : ℕ) : ℕ := (k + t + 1) * (n - (k + t))
  calc
    (∏ t ∈ Finset.range p, upwardWeight n (k + t)) =
        ∏ t ∈ Finset.range p, Real.sqrt (rad t : ℝ) / 2 := by
      apply Finset.prod_congr rfl
      intro t ht
      have ht' := Finset.mem_range.mp ht
      have hsub : k + t ≤ n := by omega
      simp [upwardWeight, rad, Nat.cast_sub hsub]
    _ = Real.sqrt ((∏ t ∈ Finset.range p, rad t : ℕ) : ℝ) / 2 ^ p := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
        ← Real.sqrt_prod _ (fun _ _ => by positivity), ← Nat.cast_prod]
    _ = (p.factorial : ℝ) / 2 ^ p *
        Real.sqrt (((k + p).choose p : ℝ) * ((n - k).choose p : ℝ)) := by
      dsimp only [rad]
      rw [factor_product]
      push_cast
      have hrad :
          (p.factorial : ℝ) * (k + p).choose p * ((p.factorial : ℝ) * (n - k).choose p) =
          (p.factorial : ℝ) ^ 2 * (((k + p).choose p : ℝ) * ((n - k).choose p : ℝ)) := by
        ring
      rw [hrad, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      ring

end OMA.S_oeis_a268759

open OMA.S_oeis_a268759 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268759.main := by
  intro n k p hk
  by_cases h : k + p ≤ n
  · rw [outerEntry, dif_pos h, outer_product _ _ _ _ rfl]
    exact weight_product n k p h
  · have hzero : (n - k).choose p = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [outerEntry, h, hzero]
