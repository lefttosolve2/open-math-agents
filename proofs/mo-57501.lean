import OMAStatements.S_mo_57501
import Mathlib

/- The third equation forces `q = i * i` and then the real part of the first equation reads
`1 = -1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, h1, -, h3⟩
  have i1 : (OMA.S_mo_57501.qi).re = 0 := rfl
  have i2 : (OMA.S_mo_57501.qi).imI = 1 := rfl
  have i3 : (OMA.S_mo_57501.qi).imJ = 0 := rfl
  have i4 : (OMA.S_mo_57501.qi).imK = 0 := rfl
  have j1 : (OMA.S_mo_57501.qj).re = 0 := rfl
  have j2 : (OMA.S_mo_57501.qj).imI = 0 := rfl
  have j3 : (OMA.S_mo_57501.qj).imJ = 1 := rfl
  have j4 : (OMA.S_mo_57501.qj).imK = 0 := rfl
  rw [one_mul, one_mul, one_mul] at h3
  rw [h3] at h1
  have h := congrArg (fun p : Quaternion ℚ => p.re) h1
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    i1, i2, i3, i4, j1, j2, j3, j4] at h
  norm_num at h
