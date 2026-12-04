import OMAStatements.S_arxiv_2604_15288

open OMA.S_arxiv_2604_15288 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15288.main := by
  classical
  intro U X Z Y _ _ _ _ pu px pz py hu _ hx hxsum hz hzsum hy hysum hpos xs y
  let m (x : X) := ∑ u, pu u * px u x
  let s (x : X) (z : Z) := ∑ u, pu u * px u x * py z u y
  have mxz (x : X) (z : Z) : obsXZ pu px pz py x z = m x*pz x z := by
    unfold obsXZ obs
    rw [sum_comm]
    simp_rw [← mul_sum, hysum, mul_one]
    simp [m, sum_mul]
  have mx (x : X) : obsX pu px pz py x = m x := by
    simp [obsX, mxz, ← mul_sum, hzsum]
  have mo (x : X) (z : Z) : obs pu px pz py x z y = pz x z * s x z := by
    unfold obs s
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have pos (x : X) (z : Z) : 0 < m x * pz x z := by
    rw [← mxz]
    exact lt_of_lt_of_le (hpos x z y) (single_le_sum (fun j _ => (hpos x z j).le) (mem_univ y))
  unfold frontDoor doEffect
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp only [mxz,mx,mo]
  have hcond (x : X) : pz x z*s x z/(m x*pz x z)*m x = s x z := by
    have h := (mul_ne_zero_iff.mp (pos x z).ne')
    field_simp [h.1,h.2]
  simp_rw [hcond]
  rw [mul_div_cancel_left₀ _ (mul_ne_zero_iff.mp (pos xs z).ne').1]
  unfold s
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro u _
  simp_rw [← sum_mul, ← mul_sum, hxsum, mul_one]
  ring
