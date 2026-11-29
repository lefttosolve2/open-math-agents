import OMAStatements.S_mo_347601

open Matrix Finset OMA.S_mo_347601
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_347601.main := by
  classical
  intro n a b x hn ha _ hx
  let w := fun i => Real.sqrt (a i)
  let c : ℝ := 1 / ((n : ℝ) * x)
  let D := diagonal b - c • vecMulVec w w
  change ∀ t : ℝ, value a b x t = (n : ℝ) * (D - t • 1).det
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcx : (n : ℝ) * c = 1 / x := by
    dsimp [c]
    field_simp
  have eq (t : ℝ) (ht : ∀ i, b i - t ≠ 0) :
      value a b x t = (n : ℝ) * (D - t • 1).det := by
    let q := fun i => b i - t
    let u := fun i => -c * w i / q i
    have hmat : D - t • 1 = diagonal q *
        (1 + replicateCol Unit u * replicateRow Unit w) := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.add_apply]
      have hcol : (replicateCol Unit u * replicateRow Unit w) i j = u i * w j := by
        simp [Matrix.mul_apply, replicateCol, replicateRow]
      rw [hcol]
      by_cases hij : i = j
      · subst j
        simp [D, q, u, Matrix.vecMulVec_apply]
        field_simp [ht i]; ring
      · simp [D, q, u, Matrix.vecMulVec_apply, hij]
        field_simp [ht i]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_one_add_replicateCol_mul_replicateRow]
    have hterm (i : Fin n) :
        (b i - a i / x - t) * (∏ j ∈ univ.erase i, (b j - t)) =
        (∏ j, q j) * (1 + (n : ℝ) * (w i * u i)) := by
      rw [← Finset.mul_prod_erase univ q (mem_univ i)]
      have hw : w i * w i = a i := by
        simpa [pow_two, w] using Real.sq_sqrt ((ha i).le)
      rw [show b i - a i / x - t = q i - a i / x by dsimp [q]; ring]
      change (q i - a i / x) * (∏ j ∈ univ.erase i, q j) =
        (q i * ∏ j ∈ univ.erase i, q j) * (1 + (n : ℝ) * (w i * u i))
      dsimp only [u]
      rw [show (n : ℝ) * (w i * (-c * w i / q i)) =
          -(((n : ℝ) * c) * (w i * w i)) / q i by ring, hw, hcx]
      field_simp [show q i ≠ 0 from ht i, hx.ne']; ring
    unfold value
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one, dotProduct]
    ring
  let Z := {t : ℝ | value a b x t = (n : ℝ) * (D - t • 1).det}
  have hclosed : IsClosed Z := by
    apply isClosed_eq
    · unfold value
      fun_prop
    · fun_prop
  have hdense : Dense ((Set.range b)ᶜ) := Set.Countable.dense_compl ℝ (Set.countable_range b)
  intro t
  have hsub : closure ((Set.range b)ᶜ) ⊆ Z := closure_minimal
    (fun z hz => eq z (fun i hi => hz ⟨i, sub_eq_zero.mp hi⟩)) hclosed
  rw [hdense.closure_eq] at hsub
  exact hsub (Set.mem_univ t)
