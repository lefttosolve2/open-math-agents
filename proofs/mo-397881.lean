import OMAStatements.S_mo_397881

namespace OMA.P_mo_397881

theorem solution : type_of% @OMA.S_mo_397881.main := by
  intro V _ _ S hcone
  constructor
  · intro hconv x hx y hy
    have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ S :=
      hconv hx hy (by norm_num) (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∈ S :=
      hcone 2 (by norm_num) _ hmid
    have heq : (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = x + y := by
      rw [smul_add, smul_smul, smul_smul]
      norm_num
    rwa [heq] at h2
  · intro hadd x hx y hy a b ha hb _
    exact hadd (a • x) (hcone a ha x hx) (b • y) (hcone b hb y hy)

end OMA.P_mo_397881

theorem OMA.solution : type_of% @OMA.S_mo_397881.main :=
  OMA.P_mo_397881.solution
