import OMAStatements.S_mo_75730

open OMA.S_mo_75730 Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75730.main) := by
  intro H
  have plane (c : Fin 2 → ℝ) : ellipsoid 0 c=Set.univ := by
    ext x
    simp [ellipsoid,quadratic]
  let v : Fin 2 → ℝ := fun _ => 1
  have vne : v≠0 := fun h => one_ne_zero (congrFun h 0)
  obtain ⟨A,z,hA,hsub,_⟩ := H 0 0 0 v PosSemidef.zero PosSemidef.zero vne.symm
    (by simp [plane]) (by simp [plane]) (by simp [plane])
  let a := quadratic A v
  have ha : 0<a := by simpa [a,quadratic] using hA.dotProduct_mulVec_pos vne
  let t := max 1 (2/a)
  have ht : 1≤t := le_max_left _ _
  have hta : 2≤t*a := (div_le_iff₀ ha).mp (le_max_right _ _)
  have h := hsub (show z+t•v ∈ ellipsoid 0 0 ∩ ellipsoid 0 v by simp [plane])
  change quadratic A (z+t•v-z) ≤ 1 at h
  rw [add_sub_cancel_left,quadratic,mulVec_smul,smul_dotProduct,dotProduct_smul] at h
  change t*(t*a) ≤ 1 at h
  have bound := mul_le_mul_of_nonneg_right ht (zero_le_two.trans hta)
  linarith
