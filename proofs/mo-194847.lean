import OMAStatements.S_mo_194847

open OMA.S_mo_194847

theorem OMA.solution : type_of% @OMA.S_mo_194847.main := by
  classical
  intro 𝕜 E ι _ _ _ _ c A v hv hc i j hij z hz
  let w : 𝕜 := inner 𝕜 (v i) (v j)
  have hw : ‖w‖ = c := hv.2.1 i j hij
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    linarith
  let u (k : ι) : 𝕜 := if k = j then z / w else 1
  have hu (k : ι) : ‖u k‖ = 1 := by
    by_cases h : k = j
    · simp [u, h, norm_div, hz, hw, hc.ne']
    · simp [u, h]
  have ho (k : ι) (hk : k ≠ j) : u k = 1 := by simp [u, hk]
  refine ⟨u, hu, ho, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro k
    simp [norm_smul, hu, hv.1 k]
  · intro k l hkl
    simp [inner_smul_left, inner_smul_right, norm_mul, hu, hv.2.1 k l hkl]
  · intro x
    simpa [inner_smul_left, norm_mul, hu] using hv.2.2 x
  · rw [ho i hij, one_smul, inner_smul_right]
    change u j * w = z
    simp [u, div_mul_cancel₀ _ hw0]
