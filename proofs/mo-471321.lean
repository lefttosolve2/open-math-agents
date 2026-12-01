import OMAStatements.S_mo_471321

/-!
Proof. Expanding the product of sums, the coefficient of `(m, z)` in `theta m y` is the number
of `v` with `|v i| ≤ m` for all `i`, `∑ v i ^ 2 = m` and `∑ v i y i = z`. Every `v` of energy
`m` has `|v i| ≤ v i ^ 2 ≤ m`, so this is exactly the number of `v` of energy `m` with projection
`z`; with `y = 0`, `z = 0` it is the number of `v` of energy `m`. Both fractions are the same.
-/

namespace OMA.S_mo_471321

theorem coeff_theta {n : ℕ} (m : ℕ) (y : Fin n → ℝ) (z : ℝ) :
    (theta m y).coeff ((m : ℤ), z) =
      ((Fintype.piFinset fun _ : Fin n => Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
        (fun v => energy v = m ∧ projection y v = z)).card := by
  unfold theta
  rw [Finset.prod_univ_sum]
  simp only [AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  rw [AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  congr 1
  apply propext
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  simp only [energy, projection]

theorem set_eq {n : ℕ} (m : ℕ) (y : Fin n → ℝ) (z : ℝ) :
    ({v : Fin n → ℤ | energy v = m ∧ projection y v = z} : Set _) =
      ↑((Fintype.piFinset fun _ : Fin n => Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
        (fun v => energy v = m ∧ projection y v = z)) := by
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, h1, h2⟩
    have hi : v i ^ 2 ≤ m := by
      rw [← h1]; unfold energy
      exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)
    have : |v i| ≤ v i ^ 2 := by
      rcases eq_or_ne (v i) 0 with h | h
      · simp [h]
      · rw [← sq_abs]; nlinarith [abs_pos.2 h, Int.one_le_abs h]
    constructor <;> [linarith [neg_abs_le (v i)]; linarith [le_abs_self (v i)]]
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩

end OMA.S_mo_471321

open OMA.S_mo_471321 in
theorem OMA.solution : type_of% @OMA.S_mo_471321.main := by
  intro n m y z _
  have hden : ({v : Fin n → ℤ | energy v = m} : Set _) =
      {v : Fin n → ℤ | energy v = m ∧ projection (0 : Fin n → ℝ) v = 0} := by
    ext v; simp [projection]
  rw [coeff_theta, coeff_theta, hden, set_eq, set_eq, Set.ncard_coe_finset,
    Set.ncard_coe_finset]
