import OMAStatements.S_arxiv_2609_30242

namespace OMA.S_arxiv_2609_30242

theorem quantumE_eq_zero_above {R : Type*} [CommRing R] (z q : ℕ → R)
    (k : ℕ) (i : ℤ) (hi : (k : ℤ) < i) : quantumE z q k i = 0 := by
  cases k with
  | zero => simp [quantumE, show i ≠ 0 by omega]
  | succ k =>
    cases k with
    | zero => simp [quantumE, show i ≠ 0 by omega, show i ≠ 1 by omega]
    | succ k =>
      have h : (k + 2 : ℤ) < i := by omega
      rw [quantumE, if_pos h]

theorem quantumE_diagonal_step {R : Type*} [CommRing R] (z q : ℕ → R) (k : ℕ) :
    quantumE z q (k + 2) ((k + 2 : ℕ) : ℤ) =
      z (k + 1) * quantumE z q (k + 1) ((k + 1 : ℕ) : ℤ) +
        q k * quantumE z q k (k : ℤ) := by
  have h : ¬ (k + 2 : ℤ) < ((k + 2 : ℕ) : ℤ) := by omega
  have h₁ : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
  have h₂ : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
  rw [quantumE, if_neg h, quantumE_eq_zero_above z q (k + 1) _ (by omega),
    h₁, h₂, zero_add]

end OMA.S_arxiv_2609_30242

open OMA.S_arxiv_2609_30242

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30242.main := by
  intro n hn
  let π := Ideal.Quotient.mk (relations n)
  let D (k : ℕ) := π (E n k (k : ℤ))
  have hzero : D 0 = 1 := by simp [D, E, quantumE, π]
  have htop : D n = 0 := by
    change Ideal.Quotient.mk (relations n) (E n n (n : ℤ)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    unfold relations
    exact Ideal.subset_span (Or.inl (Or.inl (by simp)))
  have hunit (k : ℕ) (hk : k < n) : IsUnit (π (coord Variable.q k)) := by
    let j : Fin n := ⟨k, hk⟩
    have h : π (MvPolynomial.X (Variable.q j) * MvPolynomial.X (Variable.qInv j) - 1) = 0 := by
      change Ideal.Quotient.mk (relations n) _ = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      unfold relations
      exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h
    rw [coord, dif_pos hk]
    exact isUnit_iff_dvd_one.mpr ⟨_, h.symm⟩
  have hstep (k : ℕ) : D (k + 2) =
      π (coord Variable.z (k + 1)) * D (k + 1) + π (coord Variable.q k) * D k := by
    simp only [D, E, quantumE_diagonal_step, map_add, map_mul]
  have descend (k : ℕ) (hk : k < n) (hnext : D (n - 1) ∣ D (k + 1))
      (hcur : D (n - 1) ∣ D k) : D (n - 1) ∣ D 0 := by
    induction k with
    | zero => exact hcur
    | succ k ih =>
      have hk' : k < n := by omega
      apply ih hk' hcur
      have hmul := dvd_sub hnext (dvd_mul_of_dvd_right hcur (π (coord Variable.z (k + 1))))
      rw [hstep k, add_sub_cancel_left] at hmul
      exact (hunit k hk').dvd_mul_left.mp hmul
  apply isUnit_iff_dvd_one.mpr
  change D (n - 1) ∣ 1
  rw [← hzero]
  apply descend (n - 1) (by omega) _ (dvd_refl _)
  rw [show n - 1 + 1 = n by omega, htop]
  exact dvd_zero _
