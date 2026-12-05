import OMAStatements.S_mo_371583

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_371583.main := by
  intro n A B C hA hB hBC hCB
  have h : C.transpose * B = 1 := by
    have ht := congrArg Matrix.transpose hBC
    simpa only [transpose_mul, hB, transpose_one] using ht
  rw [transpose_mul, hA, mul_assoc, h, mul_one, ← mul_assoc, hBC, one_mul]
