import OMAStatements.S_mo_508577

open OMA.S_mo_508577

theorem OMA.solution : type_of% @OMA.S_mo_508577.main := by
  constructor
  · refine ⟨fun _ => 1, ?_, ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      change (1 : ZMod 3) = 0 at h0
      exact one_ne_zero h0
    · unfold inPlane
      decide
    · intro w hw
      simpa [dot, inPlane] using hw
  · unfold inPlane dot reflect isRoot
    decide +kernel
