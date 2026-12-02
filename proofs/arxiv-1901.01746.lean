import OMAStatements.S_arxiv_1901_01746

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_01746.main := by
  intro F _ V _ _ q x y hpol
  have hxy := CliffordAlgebra.ι_sq_scalar q (x + y)
  have hx := CliffordAlgebra.ι_sq_scalar q x
  have hy := CliffordAlgebra.ι_sq_scalar q y
  have hq : q (x + y) = q x + q y := by
    unfold QuadraticMap.polar at hpol
    exact sub_eq_zero.mp (by rwa [sub_sub] at hpol)
  rw [map_add, add_mul, mul_add, mul_add, hx, hy, hq, map_add] at hxy
  have hadd : CliffordAlgebra.ι q x * CliffordAlgebra.ι q y +
      CliffordAlgebra.ι q y * CliffordAlgebra.ι q x = 0 := by
    have h1 : (algebraMap F (CliffordAlgebra q) (q x) + algebraMap F (CliffordAlgebra q) (q y)) +
        (CliffordAlgebra.ι q x * CliffordAlgebra.ι q y +
          CliffordAlgebra.ι q y * CliffordAlgebra.ι q x) =
        (algebraMap F (CliffordAlgebra q) (q x) + algebraMap F (CliffordAlgebra q) (q y)) + 0 := by
      calc (algebraMap F (CliffordAlgebra q) (q x) + algebraMap F (CliffordAlgebra q) (q y)) +
              (CliffordAlgebra.ι q x * CliffordAlgebra.ι q y +
                CliffordAlgebra.ι q y * CliffordAlgebra.ι q x)
          = (algebraMap F (CliffordAlgebra q) (q x) + CliffordAlgebra.ι q x * CliffordAlgebra.ι q y) +
              (CliffordAlgebra.ι q y * CliffordAlgebra.ι q x + algebraMap F (CliffordAlgebra q) (q y)) := by
            abel
        _ = algebraMap F (CliffordAlgebra q) (q x) + algebraMap F (CliffordAlgebra q) (q y) := hxy
        _ = (algebraMap F (CliffordAlgebra q) (q x) + algebraMap F (CliffordAlgebra q) (q y)) + 0 := by
            abel
    exact add_left_cancel h1
  exact eq_neg_of_add_eq_zero_left hadd
