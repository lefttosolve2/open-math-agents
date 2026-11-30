import A24TraceStates

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed5505 : runUniform 16 state5505 []=true := by
  apply combine_pruned state5505 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5325 : runUniform 17 state5325 []=true := by
  apply combine_pruned state5325 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5318 : runUniform 17 state5318 []=true := by
  apply combine_pruned state5318 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5309 : runUniform 17 state5309 []=true := by
  apply combine_pruned state5309 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5285 : runUniform 17 state5285 []=true := by
  apply combine_pruned state5285 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5284 : runUniform 18 state5284 []=true := by
  apply combine_pruned state5284 16 [(109, 2),(181, 2),(229, 2),(233, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state5284 109 2) []=true
      rw [show takeOrdered state5284 109 2=state5285 from rfl]
      exact closed5285
    · change runUniform 17 (takeOrdered state5284 181 2) []=true
      rw [show takeOrdered state5284 181 2=state5309 from rfl]
      exact closed5309
    · change runUniform 17 (takeOrdered state5284 229 2) []=true
      rw [show takeOrdered state5284 229 2=state5318 from rfl]
      exact closed5318
    · change runUniform 17 (takeOrdered state5284 233 2) []=true
      rw [show takeOrdered state5284 233 2=state5325 from rfl]
      exact closed5325

theorem closed5190 : runUniform 17 state5190 []=true := by
  apply combine_pruned state5190 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3623 : runUniform 16 state3623 []=true := by
  apply combine_pruned state3623 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3614 : runUniform 16 state3614 []=true := by
  apply combine_pruned state3614 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3603 : runUniform 16 state3603 []=true := by
  apply combine_pruned state3603 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3602 : runUniform 17 state3602 []=true := by
  apply combine_pruned state3602 15 [(229, 2),(233, 2),(241, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state3602 229 2) []=true
      rw [show takeOrdered state3602 229 2=state3603 from rfl]
      exact closed3603
    · change runUniform 16 (takeOrdered state3602 233 2) []=true
      rw [show takeOrdered state3602 233 2=state3614 from rfl]
      exact closed3614
    · change runUniform 16 (takeOrdered state3602 241 2) []=true
      rw [show takeOrdered state3602 241 2=state3623 from rfl]
      exact closed3623

theorem closed2727 : runUniform 17 state2727 []=true := by
  apply combine_pruned state2727 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1941 : runUniform 17 state1941 []=true := by
  apply combine_pruned state1941 15 []
  · decide +kernel
  · decide +kernel
  · simp

end Erdos1052.Fifth73.Search.Evidence
