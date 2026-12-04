import OMAStatements.S_mo_401582
namespace OMA.X_mo_401582
open OMA.S_mo_401582 Finset Polynomial

theorem moment_sub (a b : ℝ →₀ ℝ) (k : ℕ) : moment (a - b) k = moment a k - moment b k := by
  unfold moment
  exact Finsupp.sum_sub_index (fun r w1 w2 => by ring)

theorem qv_eq (a : ℝ →₀ ℝ) (h : ℝ) (hh : h ≠ 0) (k : ℕ) :
    quadraticValue a h k = (moment a (2*k) - moment a (2*k+1)) / h := by
  unfold quadraticValue moment Finsupp.sum
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  field_simp
  ring

theorem vanish (c : ℝ →₀ ℝ) (N : ℕ) (hc : c.support.card ≤ N)
    (hm : ∀ j < N, moment c j = 0) : c = 0 := by
  ext r0
  by_contra hne
  have hr0 : r0 ∈ c.support := Finsupp.mem_support_iff.mpr hne
  set P : ℝ[X] := ∏ r ∈ c.support.erase r0, (X - C r) with hP
  have hdeg : P.natDegree < N := by
    have h1 : P.natDegree ≤ ∑ r ∈ c.support.erase r0, (X - C r).natDegree :=
      Polynomial.natDegree_prod_le _ _
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one] at h1
    rw [card_erase_of_mem hr0] at h1
    have : 0 < c.support.card := card_pos.mpr ⟨r0, hr0⟩
    omega
  have hsum1 : ∑ r ∈ c.support, c r * P.eval r = c r0 * P.eval r0 := by
    apply Finset.sum_eq_single r0
    · intro r hr hrne
      rw [hP, eval_prod, Finset.prod_eq_zero (i := r) (mem_erase.mpr ⟨hrne, hr⟩)]
      · ring
      · simp
    · intro h; exact absurd hr0 h
  have hsum2 : ∑ r ∈ c.support, c r * P.eval r = 0 := by
    have : ∀ r, c r * P.eval r = ∑ k ∈ range N, P.coeff k * (c r * r ^ k) := by
      intro r
      rw [eval_eq_sum_range' hdeg, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    simp only [this]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k hk
    rw [← Finset.mul_sum]
    have := hm k (mem_range.mp hk)
    unfold moment Finsupp.sum at this
    rw [this, mul_zero]
  have hev : P.eval r0 ≠ 0 := by
    rw [hP, eval_prod, Finset.prod_ne_zero_iff]
    intro r hr
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (Ne.symm (mem_erase.mp hr).1)
  rw [hsum2] at hsum1
  exact mul_ne_zero hne hev hsum1.symm

end OMA.X_mo_401582

open OMA.X_mo_401582 in
theorem OMA.solution : type_of% @OMA.S_mo_401582.main := by
  intro h d a b hh ha hb hab
  rw [← sub_eq_zero]
  apply vanish (a - b) (2 * d)
  · calc (a - b).support.card ≤ (a.support ∪ b.support).card :=
          Finset.card_le_card Finsupp.support_sub
      _ ≤ a.support.card + b.support.card := Finset.card_union_le _ _
      _ ≤ 2 * d := by omega
  · intro j hj
    rw [moment_sub, sub_eq_zero]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
    · exact (hab k (by omega)).1
    · have h1 := (hab k (by omega)).1
      have h2 := (hab k (by omega)).2
      rw [qv_eq a h hh, qv_eq b h hh, h1] at h2
      have := (div_left_inj' hh).mp h2
      linarith
