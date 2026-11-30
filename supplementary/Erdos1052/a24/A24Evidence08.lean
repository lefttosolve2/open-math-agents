import A24TraceStates

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed5391 : runUniform 15 state5391 []=true := by
  apply combine_pruned state5391 13 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5336 : runUniform 16 state5336 []=true := by
  apply combine_pruned state5336 14 [(2633, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 15 (takeOrdered state5336 2633 2) []=true
      rw [show takeOrdered state5336 2633 2=state5391 from rfl]
      exact closed5391

theorem closed4826 : runUniform 16 state4826 []=true := by
  apply combine_pruned state4826 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4825 : runUniform 17 state4825 []=true := by
  apply combine_pruned state4825 15 [(421, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state4825 421 2) []=true
      rw [show takeOrdered state4825 421 2=state4826 from rfl]
      exact closed4826

theorem closed3589 : runUniform 17 state3589 []=true := by
  apply combine_pruned state3589 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1586 : runUniform 17 state1586 []=true := by
  apply combine_pruned state1586 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1563 : runUniform 17 state1563 []=true := by
  apply combine_pruned state1563 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1562 : runUniform 18 state1562 []=true := by
  apply combine_pruned state1562 16 [(109, 2),(181, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state1562 109 2) []=true
      rw [show takeOrdered state1562 109 2=state1563 from rfl]
      exact closed1563
    · change runUniform 17 (takeOrdered state1562 181 2) []=true
      rw [show takeOrdered state1562 181 2=state1586 from rfl]
      exact closed1586

theorem closed1514 : runUniform 17 state1514 []=true := by
  apply combine_pruned state1514 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1451 : runUniform 17 state1451 []=true := by
  apply combine_pruned state1451 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1397 : runUniform 17 state1397 []=true := by
  apply combine_pruned state1397 15 []
  · decide +kernel
  · decide +kernel
  · simp

end Erdos1052.Fifth73.Search.Evidence
