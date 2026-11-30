import OMAStatements.S_mo_368717

theorem OMA.solution : type_of% @OMA.S_mo_368717.main := by
  refine ⟨fun x y => x + y + x * y, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro x y z
    ring
  · intro x
    ring
  · rintro ⟨h, hinj, hadd⟩
    have habsorb (x : ℝ) : h (-1) = h (-1) + h x := by
      convert hadd (-1) x using 2
      ring
    have hz (x : ℝ) : h x = 0 := by linarith [habsorb x]
    exact zero_ne_one (hinj ((hz 0).trans (hz 1).symm))
